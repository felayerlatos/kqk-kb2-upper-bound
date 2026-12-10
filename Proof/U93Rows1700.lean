import U92Receivers
import U93Rows1200
import U93Rows1300
import U93Rows1301
import U93Rows1400
import U93Rows1401
import U93Rows1500
import U93Rows1501
import U93Rows1600
import U93Rows1601

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_42 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 17 (tr a (0,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,5)) (t:=(0,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_41 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_41 fit),
    True.intro⟩

theorem seat93_94 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 17 (tr a (-1,6)) (tr a (6,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(6,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_72 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_93 fit),
    True.intro⟩

theorem seat93_145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 17 (tr a (-3,6)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_144 fit),
    True.intro⟩

theorem seat93_151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 17 (tr a (-1,6)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(4,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_150 fit),
    True.intro⟩

theorem seat93_158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 17 (tr a (-3,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_155 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_157 fit),
    True.intro⟩

theorem seat93_275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 17 (tr a (-2,8)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_274 fit),
    True.intro⟩

theorem seat93_289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 17 (tr a (-2,8)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_288 fit),
    True.intro⟩

theorem seat93_293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 17 (tr a (-4,8)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_290 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_292 fit),
    True.intro⟩

theorem seat93_297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 17 (tr a (-2,7)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(6,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_72 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_93 fit),
    True.intro⟩

theorem seat93_368 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 17 (tr a (-3,8)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_288 fit),
    True.intro⟩

theorem seat93_389 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 17 (tr a (0,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,5)) (t:=(3,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_388 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_404 fit),
    True.intro⟩

theorem seat93_393 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 17 (tr a (-4,5)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_144 fit),
    True.intro⟩

theorem seat93_396 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 17 (tr a (-3,6)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_144 fit),
    True.intro⟩

theorem seat93_399 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 17 (tr a (-4,7)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_149 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_398 fit),
    True.intro⟩

theorem seat93_437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,8⟩) :
    Win n 17 (tr a (-2,4)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,4)) (t:=(6,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_423 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_431 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_436 fit),
    True.intro⟩

theorem seat93_446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 17 (tr a (-4,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_33 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_34 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_588 fit),
    True.intro⟩

theorem seat93_469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 17 (tr a (-7,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-6,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_468 fit),
    True.intro⟩

theorem seat93_475 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 17 (tr a (-1,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_288 fit),
    True.intro⟩

theorem seat93_483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 17 (tr a (-3,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_288 fit),
    True.intro⟩

theorem seat93_492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 17 (tr a (-3,7)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,7)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_694 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_491 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_370 fit),
    True.intro⟩

theorem seat93_493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 17 (tr a (-4,7)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,7)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_694 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_491 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_370 fit),
    True.intro⟩

theorem seat93_502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_501 fit),
    True.intro⟩

theorem seat93_508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_274 fit),
    True.intro⟩

theorem seat93_528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 17 (tr a (-2,8)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_288 fit),
    True.intro⟩

theorem seat93_546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,11⟩) :
    Win n 17 (tr a (-3,6)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_144 fit),
    True.intro⟩

theorem seat93_604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 17 (tr a (-5,4)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_440 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_603 fit),
    True.intro⟩

theorem seat93_609 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 17 (tr a (-5,4)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_440 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_603 fit),
    True.intro⟩

theorem seat93_642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 17 (tr a (-5,3)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_439 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_641 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_440 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_610 fit),
    True.intro⟩

theorem seat93_661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 17 (tr a (-1,6)) (tr a (-4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(-4,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_660 fit),
    True.intro⟩

theorem seat93_763 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 17 (tr a (-1,6)) (tr a (-3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(-3,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_762 fit),
    True.intro⟩

theorem seat93_982 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 17 (tr a (-3,6)) (tr a (-3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_981 fit),
    True.intro⟩

theorem seat93_1336 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 17 (tr a (-4,8)) (tr a (-6,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_934 fit),
    True.intro⟩

theorem seat93_1431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 17 (tr a (-4,8)) (tr a (-4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_934 fit),
    True.intro⟩

theorem seat93_1436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 17 (tr a (-2,7)) (tr a (-1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(-3,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_762 fit),
    True.intro⟩

theorem seat93_1454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 17 (tr a (-4,7)) (tr a (-3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1453 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_534 fit),
    True.intro⟩

theorem seat93_1562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_1564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_1565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,9)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_1657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,12⟩) :
    Win n 17 (tr a (-4,9)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1653 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1656 fit),
    True.intro⟩

theorem seat93_1664 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_1668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 17 (tr a (-2,8)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat93_1764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 17 (tr a (-3,9)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1672 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1763 fit),
    True.intro⟩

theorem seat93_1767 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,12⟩) :
    Win n 17 (tr a (-4,9)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1653 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1656 fit),
    True.intro⟩

theorem seat93_2213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 17 (tr a (-6,9)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2212 fit),
    True.intro⟩

theorem seat93_2224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 17 (tr a (-4,8)) (tr a (-5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_934 fit),
    True.intro⟩

theorem seat93_2231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_2232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,9)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_2234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,9)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat93_2275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-3,9)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat93_2297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 17 (tr a (-2,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,6)) (t:=(2,9)) (children:=[(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_654 fit),
    True.intro⟩

theorem seat93_2307 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 17 (tr a (-2,6)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,6)) (t:=(2,9)) (children:=[(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_654 fit),
    True.intro⟩

theorem seat93_2312 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 17 (tr a (-2,6)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,6)) (t:=(2,9)) (children:=[(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_654 fit),
    True.intro⟩

theorem seat93_2594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 17 (tr a (-6,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2404 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2593 fit),
    True.intro⟩

theorem seat93_2600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 17 (tr a (-2,7)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(-3,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_762 fit),
    True.intro⟩

theorem seat93_2603 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 17 (tr a (-4,7)) (tr a (-5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1453 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_534 fit),
    True.intro⟩

theorem seat93_2608 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,8)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat93_2617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 17 (tr a (-4,8)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_934 fit),
    True.intro⟩

theorem seat93_2713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 17 (tr a (-6,8)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,8)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2636 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2712 fit),
    True.intro⟩

theorem seat93_2723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,9)) (tr a (-2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_2785 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,12⟩) :
    Win n 17 (tr a (-4,9)) (tr a (-3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1653 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1656 fit),
    True.intro⟩

theorem seat93_2843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(2,8)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2837 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2842 fit),
    True.intro⟩

theorem seat93_2971 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,13⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,9)) (t:=(2,10)) (children:=[(-1,6),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2958 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2959 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2967 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2970 fit),
    True.intro⟩

theorem seat93_3115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 17 (tr a (-2,10)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3035 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3043 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3114 fit),
    True.intro⟩

theorem seat93_3118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 17 (tr a (-2,10)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(4,9)) (children:=[(-1,7),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3116 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1655 fit),
    True.intro⟩

theorem seat93_3147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 17 (tr a (-3,10)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3111 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3146 fit),
    True.intro⟩

theorem seat93_3148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 17 (tr a (-4,10)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1672 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1763 fit),
    True.intro⟩

theorem seat93_3164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 17 (tr a (-2,10)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3157 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3163 fit),
    True.intro⟩

theorem seat93_3166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-2,10)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(3,9)) (children:=[(-1,7),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3165 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2726 fit),
    True.intro⟩

theorem seat93_3177 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 17 (tr a (-3,10)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3174 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3175 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3176 fit),
    True.intro⟩

theorem seat93_3178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 17 (tr a (-3,10)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(4,9)) (children:=[(-1,7),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3116 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1655 fit),
    True.intro⟩

theorem seat93_3247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 17 (tr a (-4,10)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3175 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3180 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3246 fit),
    True.intro⟩

theorem seat93_3248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,12⟩) :
    Win n 17 (tr a (-5,10)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1653 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1656 fit),
    True.intro⟩

theorem seat93_3253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-3,10)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(3,9)) (children:=[(-1,7),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3165 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2726 fit),
    True.intro⟩

theorem seat93_3338 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 17 (tr a (-5,10)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3263 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3337 fit),
    True.intro⟩

theorem seat93_3340 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 17 (tr a (-3,9)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1672 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1763 fit),
    True.intro⟩

theorem seat93_3341 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 17 (tr a (-5,9)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_934 fit),
    True.intro⟩

theorem seat93_3467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 17 (tr a (-6,10)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-6,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3445 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3466 fit),
    True.intro⟩

theorem seat93_3524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 17 (tr a (-6,10)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3468 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3469 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3523 fit),
    True.intro⟩

theorem seat93_3636 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,13⟩) :
    Win n 17 (tr a (-8,10)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3556 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3560 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3635 fit),
    True.intro⟩

theorem seat93_3652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_3653 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,9)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_3674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,12⟩) :
    Win n 17 (tr a (-2,9)) (tr a (1,12)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_3722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 17 (tr a (-4,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3721 fit),
    True.intro⟩

theorem seat93_3730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 17 (tr a (-4,7)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1453 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_534 fit),
    True.intro⟩

theorem seat93_3773 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,11⟩) :
    Win n 17 (tr a (-6,7)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3733 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3757 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3772 fit),
    True.intro⟩

theorem seat93_3791 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 17 (tr a (-4,6)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3721 fit),
    True.intro⟩

theorem seat93_3794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 17 (tr a (-6,5)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2404 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2593 fit),
    True.intro⟩

theorem seat93_3799 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 17 (tr a (-5,6)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3721 fit),
    True.intro⟩

theorem seat93_3802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 17 (tr a (-6,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2404 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2593 fit),
    True.intro⟩

theorem seat93_3891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 17 (tr a (-8,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3890 fit),
    True.intro⟩

theorem seat93_3897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 17 (tr a (-8,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3890 fit),
    True.intro⟩

theorem seat93_4019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 17 (tr a (-10,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-9,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3913 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3995 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4018 fit),
    True.intro⟩

theorem seat93_4035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 17 (tr a (-1,5)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,6)) (t:=(2,9)) (children:=[(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_654 fit),
    True.intro⟩

theorem seat93_4063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 17 (tr a (-1,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,5)) (t:=(3,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_388 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_404 fit),
    True.intro⟩

theorem seat93_4069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 17 (tr a (-4,4)) (tr a (-1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(0,8)) (children:=[(-1,5),(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_2312 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4068 fit),
    True.intro⟩

theorem seat93_4071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 17 (tr a (-5,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_440 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_603 fit),
    True.intro⟩

theorem seat93_4076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 17 (tr a (0,5)) (tr a (6,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,5)) (t:=(0,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_41 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_41 fit),
    True.intro⟩

theorem seat93_4080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 17 (tr a (-1,6)) (tr a (7,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(7,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4077 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4079 fit),
    True.intro⟩

theorem seat93_4084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 17 (tr a (-1,6)) (tr a (-9,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(-9,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4082 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4083 fit),
    True.intro⟩

theorem seat93_4094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 17 (tr a (-1,6)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(5,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4093 fit),
    True.intro⟩

theorem seat93_4095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 17 (tr a (-3,6)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_144 fit),
    True.intro⟩

theorem seat93_4114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,10⟩) :
    Win n 17 (tr a (-2,7)) (tr a (7,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(6,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_72 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_93 fit),
    True.intro⟩

theorem seat93_4127 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 17 (tr a (-1,5)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,5)) (t:=(0,9)) (children:=[(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4126 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_70 fit),
    True.intro⟩

theorem seat93_4136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 17 (tr a (-1,6)) (tr a (-5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(-5,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4135 fit),
    True.intro⟩

theorem seat93_4157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 17 (tr a (-3,6)) (tr a (-5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_981 fit),
    True.intro⟩

theorem seat93_4159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 17 (tr a (-2,7)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(-4,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_660 fit),
    True.intro⟩

theorem seat93_4162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 17 (tr a (-4,7)) (tr a (-6,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1453 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_534 fit),
    True.intro⟩

theorem seat93_4170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_4171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,9)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_4192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,12⟩) :
    Win n 17 (tr a (-3,8)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,8)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_490 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1335 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4191 fit),
    True.intro⟩

theorem seat93_4216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,13⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,9)) (t:=(2,10)) (children:=[(-1,6),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2958 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2959 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2967 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2970 fit),
    True.intro⟩

theorem seat93_4219 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-3,10)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_4266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 17 (tr a (-4,6)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3721 fit),
    True.intro⟩

theorem seat93_4284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 17 (tr a (-6,6)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4283 fit),
    True.intro⟩

theorem seat93_4287 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 17 (tr a (-6,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4283 fit),
    True.intro⟩

theorem seat93_4301 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,10⟩) :
    Win n 17 (tr a (-8,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4288 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4289 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4300 fit),
    True.intro⟩

theorem seat93_4320 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 17 (tr a (-1,5)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,5)) (t:=(0,9)) (children:=[(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4126 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_70 fit),
    True.intro⟩

theorem seat93_4322 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 17 (tr a (-3,5)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,6)) (t:=(2,9)) (children:=[(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_654 fit),
    True.intro⟩

theorem seat93_4326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 17 (tr a (-5,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_440 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4325 fit),
    True.intro⟩

theorem seat93_4334 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 17 (tr a (-5,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_440 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4325 fit),
    True.intro⟩

theorem seat93_4337 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 17 (tr a (-5,5)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3721 fit),
    True.intro⟩

theorem seat93_4371 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,8⟩) :
    Win n 17 (tr a (-6,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4340 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4343 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4370 fit),
    True.intro⟩

theorem seat93_4395 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 17 (tr a (-8,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4372 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4394 fit),
    True.intro⟩

theorem seat93_4417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 17 (tr a (-3,7)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,7)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_148 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4415 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1452 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4416 fit),
    True.intro⟩

theorem seat93_4424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 17 (tr a (-6,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4340 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4343 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4370 fit),
    True.intro⟩

theorem seat93_4426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 17 (tr a (-2,6)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,6)) (t:=(2,9)) (children:=[(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_654 fit),
    True.intro⟩

theorem seat93_4433 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 17 (tr a (-8,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4372 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4394 fit),
    True.intro⟩

theorem seat93_4503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,7⟩) :
    Win n 17 (tr a (-10,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-9,3)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4434 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4479 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4502 fit),
    True.intro⟩

theorem seat93_4507 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 17 (tr a (-8,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4372 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4394 fit),
    True.intro⟩

theorem seat93_4516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 17 (tr a (-6,3)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4511 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4514 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4340 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4515 fit),
    True.intro⟩

#print axioms seat93_4516

end OMA.S_oeis_a225551.SolUpper93
