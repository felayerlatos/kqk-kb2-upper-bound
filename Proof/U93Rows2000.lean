import U92Receivers
import U93Rows1201
import U93Rows1300
import U93Rows1401
import U93Rows1501
import U93Rows1600
import U93Rows1601
import U93Rows1700
import U93Rows1701
import U93Rows1800
import U93Rows1801
import U93Rows1900
import U93Rows1901

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 20 (tr a (-3,4)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-3,4)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_35 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_162 fit),
    True.intro⟩

theorem seat93_296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 20 (tr a (0,7)) (tr a (7,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(-9,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_295 fit),
    True.intro⟩

theorem seat93_372 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 20 (tr a (-2,6)) (tr a (-1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-2,6)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_371 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_668 fit),
    True.intro⟩

theorem seat93_381 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-2,6)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_377 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_378 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_380 fit),
    True.intro⟩

theorem seat93_394 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 20 (tr a (-3,5)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-3,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_392 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_393 fit),
    True.intro⟩

theorem seat93_448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 20 (tr a (-4,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-4,4)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_444 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_445 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_447 fit),
    True.intro⟩

theorem seat93_450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 20 (tr a (-5,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-4,4)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_444 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_445 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_447 fit),
    True.intro⟩

theorem seat93_471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 20 (tr a (-7,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-6,4)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_945 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_447 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_470 fit),
    True.intro⟩

theorem seat93_478 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 20 (tr a (-1,7)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-1,7)) (t:=(-2,10)) (children:=[(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_477 fit),
    True.intro⟩

theorem seat93_481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-1,7)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_377 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_378 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_380 fit),
    True.intro⟩

theorem seat93_498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 20 (tr a (-1,7)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-1,7)) (t:=(-2,10)) (children:=[(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_477 fit),
    True.intro⟩

theorem seat93_506 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 20 (tr a (-2,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,8)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_504 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_505 fit),
    True.intro⟩

theorem seat93_510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 20 (tr a (-1,8)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_509 fit),
    True.intro⟩

theorem seat93_516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 20 (tr a (-2,8)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,8)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_504 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_505 fit),
    True.intro⟩

theorem seat93_525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 20 (tr a (-2,7)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_377 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_378 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_380 fit),
    True.intro⟩

theorem seat93_529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 20 (tr a (-2,8)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_509 fit),
    True.intro⟩

theorem seat93_553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 20 (tr a (-4,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-3,4)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_35 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_162 fit),
    True.intro⟩

theorem seat93_558 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 20 (tr a (-6,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-5,4)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_162 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_557 fit),
    True.intro⟩

theorem seat93_576 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,11⟩) :
    Win n 20 (tr a (-5,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,8)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_567 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_564 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_575 fit),
    True.intro⟩

theorem seat93_591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 20 (tr a (-5,6)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-5,6)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_579 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_400 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_590 fit),
    True.intro⟩

theorem seat93_1340 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,12⟩) :
    Win n 20 (tr a (-1,6)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(-4,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1339 fit),
    True.intro⟩

theorem seat93_1435 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (0,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(2,10)) (children:=[(-1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1434 fit),
    True.intro⟩

theorem seat93_1457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,11⟩) :
    Win n 20 (tr a (-2,7)) (tr a (-1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(-2,10)) (children:=[(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1455 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1456 fit),
    True.intro⟩

theorem seat93_1661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 20 (tr a (-3,9)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1660 fit),
    True.intro⟩

theorem seat93_1670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-7,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1666 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1669 fit),
    True.intro⟩

theorem seat93_2216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-7,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_2228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (0,7)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(3,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_659 fit),
    True.intro⟩

theorem seat93_2290 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(-4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2231 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2232 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2273 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2288 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2289 fit),
    True.intro⟩

theorem seat93_2291 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_2296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (0,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(3,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_659 fit),
    True.intro⟩

theorem seat93_2299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (0,7)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(2,10)) (children:=[(-1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1434 fit),
    True.intro⟩

theorem seat93_2306 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (-1,6)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(4,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    True.intro⟩

theorem seat93_2606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-2,7)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(-4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1434 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2604 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2605 fit),
    True.intro⟩

theorem seat93_2716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 20 (tr a (-3,8)) (tr a (-6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,8)) (t:=(-5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2608 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2611 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2715 fit),
    True.intro⟩

theorem seat93_2717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 20 (tr a (-2,8)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1660 fit),
    True.intro⟩

theorem seat93_2789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(-3,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2723 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2787 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2788 fit),
    True.intro⟩

theorem seat93_2790 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_2797 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 20 (tr a (-3,8)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,8)) (t:=(-2,10)) (children:=[(-1,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2796 fit),
    True.intro⟩

theorem seat93_2976 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_3150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 20 (tr a (-3,10)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,10)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2979 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2980 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3149 fit),
    True.intro⟩

theorem seat93_3250 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,9,13⟩) :
    Win n 20 (tr a (-4,10)) (tr a (-6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,10)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3249 fit),
    True.intro⟩

theorem seat93_3257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 20 (tr a (-3,10)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1660 fit),
    True.intro⟩

theorem seat93_3639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,9,13⟩) :
    Win n 20 (tr a (-5,10)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-5,10)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3262 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3638 fit),
    True.intro⟩

theorem seat93_3643 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-3,10)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_3657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(-5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3652 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3653 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3654 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3656 fit),
    True.intro⟩

theorem seat93_3658 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_3660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 20 (tr a (-1,8)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1660 fit),
    True.intro⟩

theorem seat93_3663 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_3666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-4,10)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_3670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (-7,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_3672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-3,11)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_3676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-3,10)) (tr a (1,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(1,12)) (children:=[(0,8),(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3674 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3675 fit),
    True.intro⟩

theorem seat93_3690 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_3697 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-2,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(3,10)) (children:=[(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3696 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_681 fit),
    True.intro⟩

theorem seat93_3781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (0,7)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(4,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    True.intro⟩

theorem seat93_3790 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 20 (tr a (-3,6)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_527 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_378 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3728 fit),
    True.intro⟩

theorem seat93_4022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-7,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4021 fit),
    True.intro⟩

theorem seat93_4032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 20 (tr a (0,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(0,4)) (t:=(0,9)) (children:=[(-1,6),(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4028 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4028 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4031 fit),
    True.intro⟩

theorem seat93_4070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 20 (tr a (-3,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-3,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_392 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_393 fit),
    True.intro⟩

theorem seat93_4097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 20 (tr a (-1,6)) (tr a (-7,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-1,6)) (t:=(-3,9)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4086 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4087 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4096 fit),
    True.intro⟩

theorem seat93_4118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 20 (tr a (-2,7)) (tr a (6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(7,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_285 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4114 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_947 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4117 fit),
    True.intro⟩

theorem seat93_4145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (-1,6)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(-5,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3696 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4144 fit),
    True.intro⟩

theorem seat93_4148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (-1,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(3,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_659 fit),
    True.intro⟩

theorem seat93_4165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-2,6)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(-5,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2227 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4159 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4163 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4164 fit),
    True.intro⟩

theorem seat93_4174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_4177 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-8,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1666 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1669 fit),
    True.intro⟩

theorem seat93_4178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-8,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_4187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-2,7)) (tr a (-6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(-5,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2227 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4159 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4163 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4164 fit),
    True.intro⟩

theorem seat93_4193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,12⟩) :
    Win n 20 (tr a (-3,8)) (tr a (-7,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,8)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_891 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4189 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4192 fit),
    True.intro⟩

theorem seat93_4198 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (-6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_4202 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_4206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,13⟩) :
    Win n 20 (tr a (-3,10)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,10)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4203 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4205 fit),
    True.intro⟩

theorem seat93_4212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_4222 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 20 (tr a (-3,10)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,10)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4215 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4220 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3259 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4221 fit),
    True.intro⟩

theorem seat93_4228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (-8,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_4241 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (-4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_4244 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 20 (tr a (-3,10)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,10)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2979 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2980 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3149 fit),
    True.intro⟩

theorem seat93_4245 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,9,13⟩) :
    Win n 20 (tr a (-4,10)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,10)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3249 fit),
    True.intro⟩

theorem seat93_4264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 20 (tr a (-4,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,7)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_378 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4262 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4263 fit),
    True.intro⟩

theorem seat93_4314 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 20 (tr a (-5,5)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-4,5)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4310 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4311 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4312 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4313 fit),
    True.intro⟩

theorem seat93_4327 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 20 (tr a (-4,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-4,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_158 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4326 fit),
    True.intro⟩

theorem seat93_4330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,12⟩) :
    Win n 20 (tr a (0,6)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(5,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4144 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3696 fit),
    True.intro⟩

theorem seat93_4397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-6,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-6,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4334 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4338 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4396 fit),
    True.intro⟩

theorem seat93_4405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-6,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-6,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4334 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4338 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4396 fit),
    True.intro⟩

theorem seat93_4419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-2,6)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(5,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4414 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_943 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4418 fit),
    True.intro⟩

theorem seat93_4506 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-7,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4505 fit),
    True.intro⟩

theorem seat93_4563 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,9⟩) :
    Win n 20 (tr a (-9,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-9,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4562 fit),
    True.intro⟩

theorem seat93_4671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 20 (tr a (-5,9)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-5,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4579 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4580 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4670 fit),
    True.intro⟩

theorem seat93_4676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (-3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_4775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 20 (tr a (-3,10)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,10)) (t:=(-2,10)) (children:=[(-1,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4678 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4773 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4774 fit),
    True.intro⟩

theorem seat93_4776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,9,13⟩) :
    Win n 20 (tr a (-4,10)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,10)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3249 fit),
    True.intro⟩

theorem seat93_4786 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 20 (tr a (-4,9)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,9)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4784 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1660 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4785 fit),
    True.intro⟩

theorem seat93_5009 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 20 (tr a (-2,11)) (tr a (1,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,11)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5006 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5008 fit),
    True.intro⟩

theorem seat93_5022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 20 (tr a (-2,11)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,11)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5006 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5008 fit),
    True.intro⟩

theorem seat93_5023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,11)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3172 fit),
    True.intro⟩

theorem seat93_5184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 20 (tr a (-4,11)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,11)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5180 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5182 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5183 fit),
    True.intro⟩

theorem seat93_5187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 20 (tr a (-4,11)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,11)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5180 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5182 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5183 fit),
    True.intro⟩

theorem seat93_5207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 20 (tr a (-3,11)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,11)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5201 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5206 fit),
    True.intro⟩

theorem seat93_5208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-3,11)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3172 fit),
    True.intro⟩

theorem seat93_5209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,9,13⟩) :
    Win n 20 (tr a (-5,11)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,10)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3249 fit),
    True.intro⟩

theorem seat93_5352 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 20 (tr a (-5,11)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,10)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5349 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5350 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3258 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5351 fit),
    True.intro⟩

theorem seat93_5946 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,8,15⟩) :
    Win n 20 (tr a (-7,11)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,11)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5649 fit),
    link91 (d:=1) (m:=false) (c:=⟨-18,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5945 fit),
    True.intro⟩

theorem seat93_5966 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 20 (tr a (-2,11)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,11)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5006 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5008 fit),
    True.intro⟩

theorem seat93_5969 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 20 (tr a (-1,11)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-1,11)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5967 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5968 fit),
    True.intro⟩

theorem seat93_5972 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,13⟩) :
    Win n 20 (tr a (-4,11)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,10)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4203 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4205 fit),
    True.intro⟩

theorem seat93_5995 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 20 (tr a (-2,11)) (tr a (2,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,11)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5006 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5008 fit),
    True.intro⟩

theorem seat93_6046 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 20 (tr a (-3,11)) (tr a (1,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,11)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6044 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5180 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6045 fit),
    True.intro⟩

theorem seat93_6048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 20 (tr a (-3,11)) (tr a (2,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,11)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5201 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5206 fit),
    True.intro⟩

theorem seat93_6061 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 20 (tr a (-4,11)) (tr a (1,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,11)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6054 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6055 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6059 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6060 fit),
    True.intro⟩

theorem seat93_6091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-4,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_6153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,11⟩) :
    Win n 20 (tr a (-5,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-5,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6094 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6152 fit),
    True.intro⟩

theorem seat93_6255 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,11⟩) :
    Win n 20 (tr a (-7,7)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6154 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6155 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6254 fit),
    True.intro⟩

theorem seat93_6272 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 20 (tr a (-2,7)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_527 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_378 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3728 fit),
    True.intro⟩

theorem seat93_6279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6274 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6278 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4579 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4580 fit),
    True.intro⟩

theorem seat93_6280 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_6288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 20 (tr a (-3,7)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,7)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_378 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4262 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4263 fit),
    True.intro⟩

theorem seat93_6293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-7,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4021 fit),
    True.intro⟩

theorem seat93_6296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,11⟩) :
    Win n 20 (tr a (-4,6)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,7)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_943 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_298 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6094 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6095 fit),
    True.intro⟩

theorem seat93_6298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,11⟩) :
    Win n 20 (tr a (-6,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-5,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6094 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6152 fit),
    True.intro⟩

theorem seat93_6301 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-7,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4021 fit),
    True.intro⟩

theorem seat93_6488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,9⟩) :
    Win n 20 (tr a (-9,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-9,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6302 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6487 fit),
    True.intro⟩

theorem seat93_6494 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,9⟩) :
    Win n 20 (tr a (-9,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-9,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6302 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6487 fit),
    True.intro⟩

theorem seat93_6604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,9⟩) :
    Win n 20 (tr a (-11,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=19) (u:=(-11,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6496 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6603 fit),
    True.intro⟩

theorem seat93_6623 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,11⟩) :
    Win n 20 (tr a (-5,4)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-5,4)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6611 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6621 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4334 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6622 fit),
    True.intro⟩

theorem seat93_6630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 20 (tr a (-1,6)) (tr a (6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(6,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6629 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_527 fit),
    True.intro⟩

theorem seat93_6637 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 20 (tr a (0,7)) (tr a (7,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(6,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6629 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_527 fit),
    True.intro⟩

theorem seat93_6639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-9,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1666 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1669 fit),
    True.intro⟩

theorem seat93_6640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-9,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_6665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 20 (tr a (-2,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-2,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6662 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6663 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6664 fit),
    True.intro⟩

theorem seat93_6667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 20 (tr a (-4,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-4,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_158 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4326 fit),
    True.intro⟩

#print axioms seat93_6667

end OMA.S_oeis_a225551.SolUpper93
