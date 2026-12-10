import U92Receivers
import U93Rows1300
import U93Rows1500
import U93Rows1600
import U93Rows1700
import U93Rows1701
import U93Rows1800
import U93Rows1801
import U93Rows1900
import U93Rows1901
import U93Rows2000
import U93Rows2001

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 21 (tr a (0,6)) (tr a (6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,7)) (t:=(6,10)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_296 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_298 fit),
    True.intro⟩

theorem seat93_373 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 21 (tr a (-1,6)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(0,10)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_372 fit),
    True.intro⟩

theorem seat93_401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 21 (tr a (-4,5)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-3,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_374 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_381 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_396 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_400 fit),
    True.intro⟩

theorem seat93_472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 21 (tr a (-6,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-6,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_450 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_471 fit),
    True.intro⟩

theorem seat93_479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 21 (tr a (0,7)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,7)) (t:=(4,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_478 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_369 fit),
    True.intro⟩

theorem seat93_484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 21 (tr a (-3,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(3,10)) (children:=[(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_481 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_483 fit),
    True.intro⟩

theorem seat93_499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,11⟩) :
    Win n 21 (tr a (0,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,7)) (t:=(2,10)) (children:=[(-1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_498 fit),
    True.intro⟩

theorem seat93_507 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 21 (tr a (-2,7)) (tr a (-1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(1,11)) (children:=[(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_506 fit),
    True.intro⟩

theorem seat93_512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 21 (tr a (-1,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_511 fit),
    True.intro⟩

theorem seat93_517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 21 (tr a (-2,8)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_511 fit),
    True.intro⟩

theorem seat93_522 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 21 (tr a (-2,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_511 fit),
    True.intro⟩

theorem seat93_523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 21 (tr a (-3,7)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(1,11)) (children:=[(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_506 fit),
    True.intro⟩

theorem seat93_533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 21 (tr a (-3,8)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(1,11)) (children:=[(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_506 fit),
    True.intro⟩

theorem seat93_538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 21 (tr a (-3,6)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-3,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_374 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_381 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_396 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_400 fit),
    True.intro⟩

theorem seat93_559 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,11⟩) :
    Win n 21 (tr a (-5,4)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-5,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_558 fit),
    True.intro⟩

theorem seat93_1342 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 21 (tr a (-1,5)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_984 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1340 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_667 fit),
    True.intro⟩

theorem seat93_1348 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 21 (tr a (0,6)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_984 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1340 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_667 fit),
    True.intro⟩

theorem seat93_1458 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-1,7)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1435 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1457 fit),
    True.intro⟩

theorem seat93_1662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-1,8)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(4,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1658 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1661 fit),
    True.intro⟩

theorem seat93_2217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-1,8)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-6,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1663 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2216 fit),
    True.intro⟩

theorem seat93_2229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-1,7)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1435 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1457 fit),
    True.intro⟩

theorem seat93_2292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-1,8)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-4,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2230 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2291 fit),
    True.intro⟩

theorem seat93_2298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 21 (tr a (-1,6)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1341 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2296 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2297 fit),
    True.intro⟩

theorem seat93_2309 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-3,5)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2305 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2306 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2308 fit),
    True.intro⟩

theorem seat93_2599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-1,7)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1435 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1457 fit),
    True.intro⟩

theorem seat93_2719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-3,8)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2718 fit),
    True.intro⟩

theorem seat93_2791 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-1,8)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-3,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2722 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2790 fit),
    True.intro⟩

theorem seat93_2798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-3,8)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2718 fit),
    True.intro⟩

theorem seat93_3640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 21 (tr a (-4,10)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,10)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3256 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3639 fit),
    True.intro⟩

theorem seat93_3644 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,10)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,10)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3643 fit),
    True.intro⟩

theorem seat93_3645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 21 (tr a (-4,10)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,10)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3256 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3639 fit),
    True.intro⟩

theorem seat93_3648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-3,10)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,10)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3643 fit),
    True.intro⟩

theorem seat93_3659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-1,8)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-5,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3651 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3658 fit),
    True.intro⟩

theorem seat93_3667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 21 (tr a (-3,10)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,10)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3665 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3666 fit),
    True.intro⟩

theorem seat93_3673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,10)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3672 fit),
    True.intro⟩

theorem seat93_3684 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 21 (tr a (-1,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3683 fit),
    True.intro⟩

theorem seat93_3723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 21 (tr a (-3,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-3,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2307 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3722 fit),
    True.intro⟩

theorem seat93_3780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-2,6)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2305 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2306 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2308 fit),
    True.intro⟩

theorem seat93_3783 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-1,7)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1435 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1457 fit),
    True.intro⟩

theorem seat93_3785 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 21 (tr a (-3,6)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-3,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2307 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3722 fit),
    True.intro⟩

theorem seat93_3793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,11⟩) :
    Win n 21 (tr a (-5,5)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-4,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3790 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3792 fit),
    True.intro⟩

theorem seat93_4072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 21 (tr a (-4,4)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=20) (u:=(-4,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(0,6),(0,8),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_158 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4070 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_554 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_557 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4071 fit),
    True.intro⟩

theorem seat93_4098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 21 (tr a (0,5)) (tr a (6,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(6,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4097 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4094 fit),
    True.intro⟩

theorem seat93_4101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 21 (tr a (-1,6)) (tr a (-7,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(0,10)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_372 fit),
    True.intro⟩

theorem seat93_4149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,12⟩) :
    Win n 21 (tr a (0,5)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4139 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4145 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4146 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4148 fit),
    True.intro⟩

theorem seat93_4150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 21 (tr a (-2,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1341 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2296 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2297 fit),
    True.intro⟩

theorem seat93_4166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,12⟩) :
    Win n 21 (tr a (-1,6)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(-4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1341 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2296 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_984 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4165 fit),
    True.intro⟩

theorem seat93_4168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-1,7)) (tr a (-6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1435 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1457 fit),
    True.intro⟩

theorem seat93_4175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-1,8)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(5,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4169 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4174 fit),
    True.intro⟩

theorem seat93_4179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-1,8)) (tr a (-7,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-7,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4178 fit),
    True.intro⟩

theorem seat93_4194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-3,8)) (tr a (-7,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2718 fit),
    True.intro⟩

theorem seat93_4224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 21 (tr a (-4,10)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,10)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3256 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3639 fit),
    True.intro⟩

theorem seat93_4235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 21 (tr a (-2,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3683 fit),
    True.intro⟩

theorem seat93_4246 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 21 (tr a (-4,10)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,10)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3256 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3639 fit),
    True.intro⟩

theorem seat93_4250 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-1,9)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,10)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3643 fit),
    True.intro⟩

theorem seat93_4256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,12⟩) :
    Win n 21 (tr a (-2,8)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3683 fit),
    True.intro⟩

theorem seat93_4260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 21 (tr a (-3,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3683 fit),
    True.intro⟩

theorem seat93_4304 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 21 (tr a (-5,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-5,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4303 fit),
    True.intro⟩

theorem seat93_4331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,12⟩) :
    Win n 21 (tr a (-2,5)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4330 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3697 fit),
    True.intro⟩

theorem seat93_4332 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 21 (tr a (-4,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-3,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2307 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3722 fit),
    True.intro⟩

theorem seat93_4400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,12⟩) :
    Win n 21 (tr a (-1,6)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4330 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3697 fit),
    True.intro⟩

theorem seat93_4420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 21 (tr a (-4,5)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-3,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4407 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4419 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4264 fit),
    True.intro⟩

theorem seat93_4421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 21 (tr a (-6,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-5,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4303 fit),
    True.intro⟩

theorem seat93_4564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 21 (tr a (-8,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-8,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4423 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4506 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4563 fit),
    True.intro⟩

theorem seat93_4572 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-2,9)) (tr a (-6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-5,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3651 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3658 fit),
    True.intro⟩

theorem seat93_4574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,9)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,10)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3643 fit),
    True.intro⟩

theorem seat93_4672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 21 (tr a (-4,9)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1658 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4671 fit),
    True.intro⟩

theorem seat93_4777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 21 (tr a (-4,10)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,10)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3256 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3639 fit),
    True.intro⟩

theorem seat93_4782 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-2,9)) (tr a (-1,13)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-3,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2722 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2790 fit),
    True.intro⟩

theorem seat93_4787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 21 (tr a (-4,9)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1658 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4671 fit),
    True.intro⟩

theorem seat93_5010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (1,13)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(1,12)) (children:=[(-1,9),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5009 fit),
    True.intro⟩

theorem seat93_5012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (2,13)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(1,12)) (children:=[(-1,9),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5009 fit),
    True.intro⟩

theorem seat93_5016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,10)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,10)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3643 fit),
    True.intro⟩

theorem seat93_5019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3672 fit),
    True.intro⟩

theorem seat93_5185 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 21 (tr a (-3,11)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,11)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5022 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5023 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5184 fit),
    True.intro⟩

theorem seat93_5210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 21 (tr a (-4,11)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,11)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5207 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5208 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5209 fit),
    True.intro⟩

theorem seat93_5947 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,9,15⟩) :
    Win n 21 (tr a (-6,11)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-6,11)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,9,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5348 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5352 fit),
    link91 (d:=1) (m:=false) (c:=⟨-18,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5946 fit),
    True.intro⟩

theorem seat93_5953 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(1,12)) (children:=[(-1,9),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5009 fit),
    True.intro⟩

theorem seat93_5954 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3672 fit),
    True.intro⟩

theorem seat93_5955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 21 (tr a (-4,11)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,11)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5207 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5208 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5209 fit),
    True.intro⟩

theorem seat93_5964 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(1,12)) (children:=[(-1,9),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5009 fit),
    True.intro⟩

theorem seat93_5965 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3672 fit),
    True.intro⟩

theorem seat93_5971 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,11)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5969 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5970 fit),
    True.intro⟩

theorem seat93_5974 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 21 (tr a (-4,11)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,11)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5207 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5208 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5209 fit),
    True.intro⟩

theorem seat93_5993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (-3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(1,12)) (children:=[(-1,9),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5009 fit),
    True.intro⟩

theorem seat93_5994 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (-3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3672 fit),
    True.intro⟩

theorem seat93_5996 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,10)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3643 fit),
    True.intro⟩

theorem seat93_6049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-3,11)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,10)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3643 fit),
    True.intro⟩

theorem seat93_6084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,12⟩) :
    Win n 21 (tr a (-2,8)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3683 fit),
    True.intro⟩

theorem seat93_6089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 21 (tr a (-2,8)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3683 fit),
    True.intro⟩

theorem seat93_6256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 21 (tr a (-6,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-6,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6093 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6255 fit),
    True.intro⟩

theorem seat93_6271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,11⟩) :
    Win n 21 (tr a (-4,6)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-4,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3790 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3792 fit),
    True.intro⟩

theorem seat93_6281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-1,8)) (tr a (6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(6,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6273 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6279 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6280 fit),
    True.intro⟩

theorem seat93_6286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-3,8)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2718 fit),
    True.intro⟩

theorem seat93_6290 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 21 (tr a (-5,6)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-5,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4303 fit),
    True.intro⟩

theorem seat93_6299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,11⟩) :
    Win n 21 (tr a (-6,5)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-5,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6295 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6296 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6298 fit),
    True.intro⟩

theorem seat93_6489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 21 (tr a (-8,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-8,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6300 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6488 fit),
    True.intro⟩

theorem seat93_6492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 21 (tr a (-8,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-8,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6300 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6488 fit),
    True.intro⟩

theorem seat93_6605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,9⟩) :
    Win n 21 (tr a (-10,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=20) (u:=(-10,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6493 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6494 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6604 fit),
    True.intro⟩

theorem seat93_6631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,11⟩) :
    Win n 21 (tr a (-3,5)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6625 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6630 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4407 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3790 fit),
    True.intro⟩

theorem seat93_6636 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,11⟩) :
    Win n 21 (tr a (-2,6)) (tr a (6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6625 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6630 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4407 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3790 fit),
    True.intro⟩

theorem seat93_6641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-1,8)) (tr a (-8,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-8,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6638 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6639 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6640 fit),
    True.intro⟩

theorem seat93_6643 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-1,7)) (tr a (6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1435 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1457 fit),
    True.intro⟩

theorem seat93_6645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 21 (tr a (-3,6)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-3,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4407 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4419 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4264 fit),
    True.intro⟩

theorem seat93_6688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-2,9)) (tr a (-7,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-6,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1663 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2216 fit),
    True.intro⟩

theorem seat93_6694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-3,9)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,10)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3643 fit),
    True.intro⟩

theorem seat93_6699 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(1,12)) (children:=[(-1,9),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5009 fit),
    True.intro⟩

theorem seat93_6700 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3672 fit),
    True.intro⟩

theorem seat93_6713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (-4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(1,12)) (children:=[(-1,9),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5009 fit),
    True.intro⟩

theorem seat93_6714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (-4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3672 fit),
    True.intro⟩

theorem seat93_6731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(1,12)) (children:=[(-1,9),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5009 fit),
    True.intro⟩

theorem seat93_6732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,12)) (children:=[(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3672 fit),
    True.intro⟩

theorem seat93_6734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 21 (tr a (-2,11)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,11)) (t:=(2,11)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5969 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5970 fit),
    True.intro⟩

theorem seat93_6737 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 21 (tr a (-3,11)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,11)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5022 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5023 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5184 fit),
    True.intro⟩

theorem seat93_6738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 21 (tr a (-5,11)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,10)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3256 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3639 fit),
    True.intro⟩

theorem seat93_6756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-3,8)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2718 fit),
    True.intro⟩

theorem seat93_6758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-2,9)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-4,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2230 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2291 fit),
    True.intro⟩

theorem seat93_6761 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 21 (tr a (-4,9)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1658 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4671 fit),
    True.intro⟩

theorem seat93_6802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,12⟩) :
    Win n 21 (tr a (-4,8)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6090 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6801 fit),
    True.intro⟩

theorem seat93_6811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,12⟩) :
    Win n 21 (tr a (-5,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6090 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6801 fit),
    True.intro⟩

theorem seat93_6838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,11⟩) :
    Win n 21 (tr a (-6,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-6,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6297 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6815 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6837 fit),
    True.intro⟩

theorem seat93_6921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 21 (tr a (-8,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-8,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6839 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6840 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6920 fit),
    True.intro⟩

theorem seat93_6941 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 21 (tr a (-8,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-8,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4423 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4506 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4563 fit),
    True.intro⟩

theorem seat93_6946 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,12⟩) :
    Win n 21 (tr a (-5,5)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-4,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6944 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6945 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6815 fit),
    True.intro⟩

theorem seat93_6947 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,11⟩) :
    Win n 21 (tr a (-7,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-6,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6297 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6815 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6837 fit),
    True.intro⟩

theorem seat93_6950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 21 (tr a (-8,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-8,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4423 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4506 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4563 fit),
    True.intro⟩

theorem seat93_6997 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 21 (tr a (-10,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=20) (u:=(-9,3)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6951 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6952 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6996 fit),
    True.intro⟩

theorem seat93_7123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,9⟩) :
    Win n 21 (tr a (-10,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=20) (u:=(-10,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7001 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7122 fit),
    True.intro⟩

theorem seat93_7126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,8⟩) :
    Win n 21 (tr a (-10,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=20) (u:=(-10,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7001 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7122 fit),
    True.intro⟩

theorem seat93_7177 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,8⟩) :
    Win n 21 (tr a (-12,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=20) (u:=(-12,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7127 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7176 fit),
    True.intro⟩

#print axioms seat93_7177

end OMA.S_oeis_a225551.SolUpper93
