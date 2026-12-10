import U92Receivers
import U93Rows1300
import U93Rows1400
import U93Rows1401
import U93Rows1500
import U93Rows1501
import U93Rows1600
import U93Rows1601
import U93Rows1700
import U93Rows1701

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_35 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 18 (tr a (-2,4)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-2,4)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_22 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_387 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_32 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_33 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_34 fit),
    True.intro⟩

theorem seat93_71 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-1,5)) (t:=(0,9)) (children:=[(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_42 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_70 fit),
    True.intro⟩

theorem seat93_146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(5,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_94 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_139 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_145 fit),
    True.intro⟩

theorem seat93_153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 18 (tr a (-3,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_151 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    True.intro⟩

theorem seat93_284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (7,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_272 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_283 fit),
    True.intro⟩

theorem seat93_287 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-11,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_272 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_283 fit),
    True.intro⟩

theorem seat93_294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-11,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_289 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_293 fit),
    True.intro⟩

theorem seat93_369 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,10⟩) :
    Win n 18 (tr a (-1,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_368 fit),
    True.intro⟩

theorem seat93_374 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 18 (tr a (-2,6)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_151 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    True.intro⟩

theorem seat93_376 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_289 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_293 fit),
    True.intro⟩

theorem seat93_380 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,10⟩) :
    Win n 18 (tr a (-3,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_368 fit),
    True.intro⟩

theorem seat93_390 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-1,5)) (t:=(2,8)) (children:=[(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_389 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_409 fit),
    True.intro⟩

theorem seat93_391 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_151 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    True.intro⟩

theorem seat93_397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,10⟩) :
    Win n 18 (tr a (-2,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_368 fit),
    True.intro⟩

theorem seat93_444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 18 (tr a (-3,4)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-3,4)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_411 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_437 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_439 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_440 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_443 fit),
    True.intro⟩

theorem seat93_470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 18 (tr a (-6,4)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-6,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_451 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_453 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_948 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_469 fit),
    True.intro⟩

theorem seat93_476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 18 (tr a (-2,7)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,7)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_475 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_660 fit),
    True.intro⟩

theorem seat93_494 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 18 (tr a (-5,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,7)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_492 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_483 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_493 fit),
    True.intro⟩

theorem seat93_503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 18 (tr a (-3,9)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_502 fit),
    True.intro⟩

theorem seat93_511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 18 (tr a (-3,8)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_502 fit),
    True.intro⟩

theorem seat93_513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 18 (tr a (-2,7)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,7)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_475 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_660 fit),
    True.intro⟩

theorem seat93_543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 18 (tr a (-4,7)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,7)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_492 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_483 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_493 fit),
    True.intro⟩

theorem seat93_545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 18 (tr a (-3,6)) (tr a (2,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(0,6),(0,8),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_544 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_994 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_144 fit),
    True.intro⟩

theorem seat93_547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 18 (tr a (-4,6)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-4,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_994 fit),
    True.intro⟩

theorem seat93_567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 18 (tr a (-3,8)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_272 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_283 fit),
    True.intro⟩

theorem seat93_579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 18 (tr a (-4,6)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-4,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_994 fit),
    True.intro⟩

theorem seat93_590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 18 (tr a (-5,6)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-4,7)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_399 fit),
    True.intro⟩

theorem seat93_598 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 18 (tr a (-5,5)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-5,5)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_595 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_393 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_597 fit),
    True.intro⟩

theorem seat93_644 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 18 (tr a (-7,4)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-6,3)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_635 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_643 fit),
    True.intro⟩

theorem seat93_662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 18 (tr a (0,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(3,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    True.intro⟩

theorem seat93_764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,11⟩) :
    Win n 18 (tr a (0,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(2,9)) (children:=[(-1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_763 fit),
    True.intro⟩

theorem seat93_983 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,10⟩) :
    Win n 18 (tr a (-2,6)) (tr a (-1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(-2,9)) (children:=[(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_980 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_982 fit),
    True.intro⟩

theorem seat93_1337 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(-5,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_986 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_987 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1336 fit),
    True.intro⟩

theorem seat93_1338 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_1341 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,11⟩) :
    Win n 18 (tr a (0,6)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(2,9)) (children:=[(-1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_763 fit),
    True.intro⟩

theorem seat93_1344 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 18 (tr a (-2,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_350 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    True.intro⟩

theorem seat93_1432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(-3,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1350 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1430 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1431 fit),
    True.intro⟩

theorem seat93_1433 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_1455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 18 (tr a (-3,7)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,7)) (t:=(-2,9)) (children:=[(-1,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1437 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1449 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1454 fit),
    True.intro⟩

theorem seat93_1563 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_1658 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 18 (tr a (-3,9)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1564 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1565 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1657 fit),
    True.intro⟩

theorem seat93_1659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-3,9)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_1663 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (-6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_1665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-3,10)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_1669 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 18 (tr a (-3,9)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(1,11)) (children:=[(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1667 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1668 fit),
    True.intro⟩

theorem seat93_1765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 18 (tr a (-3,9)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    True.intro⟩

theorem seat93_2214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,13⟩) :
    Win n 18 (tr a (-5,9)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1766 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1767 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2213 fit),
    True.intro⟩

theorem seat93_2225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(-4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2220 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2221 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2223 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2224 fit),
    True.intro⟩

theorem seat93_2226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_2230 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_2273 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 18 (tr a (-3,9)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,9)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2233 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2234 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2272 fit),
    True.intro⟩

theorem seat93_2288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 18 (tr a (-4,9)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,9)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2274 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2287 fit),
    True.intro⟩

theorem seat93_2315 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 18 (tr a (-4,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,6)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2311 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2312 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2314 fit),
    True.intro⟩

theorem seat93_2604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 18 (tr a (-3,7)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,7)) (t:=(-4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_665 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2601 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2602 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2603 fit),
    True.intro⟩

theorem seat93_2611 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 18 (tr a (-4,8)) (tr a (-6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2610 fit),
    True.intro⟩

theorem seat93_2615 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    True.intro⟩

theorem seat93_2714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,12⟩) :
    Win n 18 (tr a (-5,8)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2617 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2713 fit),
    True.intro⟩

theorem seat93_2722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_2786 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 18 (tr a (-3,9)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,9)) (t:=(-2,9)) (children:=[(-1,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2784 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2785 fit),
    True.intro⟩

theorem seat93_2787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 18 (tr a (-4,9)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,9)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2274 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2287 fit),
    True.intro⟩

theorem seat93_2795 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 18 (tr a (-4,8)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2610 fit),
    True.intro⟩

theorem seat93_2974 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 18 (tr a (-2,10)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2973 fit),
    True.intro⟩

theorem seat93_2979 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 18 (tr a (-2,10)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2973 fit),
    True.intro⟩

theorem seat93_3149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 18 (tr a (-3,10)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,10)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3115 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3118 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3148 fit),
    True.intro⟩

theorem seat93_3171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,13⟩) :
    Win n 18 (tr a (-3,10)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,10)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3166 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3170 fit),
    True.intro⟩

theorem seat93_3249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 18 (tr a (-4,10)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,10)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3177 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3178 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3247 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3248 fit),
    True.intro⟩

theorem seat93_3251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 18 (tr a (-2,10)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2973 fit),
    True.intro⟩

theorem seat93_3252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 18 (tr a (-2,10)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1564 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2275 fit),
    True.intro⟩

theorem seat93_3255 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 18 (tr a (-4,10)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,10)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3253 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3254 fit),
    True.intro⟩

theorem seat93_3258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 18 (tr a (-4,10)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,10)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3253 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3254 fit),
    True.intro⟩

theorem seat93_3259 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,13⟩) :
    Win n 18 (tr a (-3,10)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,10)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3166 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3170 fit),
    True.intro⟩

theorem seat93_3260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 18 (tr a (-3,10)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1564 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2275 fit),
    True.intro⟩

theorem seat93_3261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 18 (tr a (-5,10)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,9)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2274 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2287 fit),
    True.intro⟩

theorem seat93_3342 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 18 (tr a (-5,10)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,9)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3339 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3340 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3341 fit),
    True.intro⟩

theorem seat93_3637 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,7,13⟩) :
    Win n 18 (tr a (-7,10)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3467 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3524 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3636 fit),
    True.intro⟩

theorem seat93_3651 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_3654 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 18 (tr a (-3,9)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,9)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2233 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2234 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2272 fit),
    True.intro⟩

theorem seat93_3655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 18 (tr a (-4,9)) (tr a (-6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,9)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2274 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2287 fit),
    True.intro⟩

theorem seat93_3683 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-3,8)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_3728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 18 (tr a (-3,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    True.intro⟩

theorem seat93_3774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 18 (tr a (-5,7)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3729 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3773 fit),
    True.intro⟩

theorem seat93_3789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 18 (tr a (-3,6)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,6)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2311 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2312 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2314 fit),
    True.intro⟩

theorem seat93_3800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 18 (tr a (-5,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,6)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3797 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_433 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3799 fit),
    True.intro⟩

theorem seat93_3892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 18 (tr a (-7,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3801 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3802 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3891 fit),
    True.intro⟩

theorem seat93_3895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 18 (tr a (-7,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3801 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3802 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3891 fit),
    True.intro⟩

theorem seat93_4020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,9⟩) :
    Win n 18 (tr a (-9,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3896 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3897 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4019 fit),
    True.intro⟩

theorem seat93_4030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 18 (tr a (-2,4)) (tr a (-3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-2,4)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_22 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_387 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_32 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_33 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_34 fit),
    True.intro⟩

theorem seat93_4037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 18 (tr a (-1,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-2,5)) (t:=(1,9)) (children:=[(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4036 fit),
    True.intro⟩

theorem seat93_4064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 18 (tr a (-2,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-2,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4062 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4063 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_405 fit),
    True.intro⟩

theorem seat93_4085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 18 (tr a (-1,6)) (tr a (-8,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(-8,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4084 fit),
    True.intro⟩

theorem seat93_4096 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 18 (tr a (-2,6)) (tr a (-4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(4,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4094 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2311 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4095 fit),
    True.intro⟩

theorem seat93_4115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_272 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_283 fit),
    True.intro⟩

theorem seat93_4116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_289 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_293 fit),
    True.intro⟩

theorem seat93_4137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (-4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(-4,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4136 fit),
    True.intro⟩

theorem seat93_4142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-7,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4141 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_283 fit),
    True.intro⟩

theorem seat93_4143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-7,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_4146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 18 (tr a (0,6)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(3,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    True.intro⟩

theorem seat93_4158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,11⟩) :
    Win n 18 (tr a (-2,6)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(-4,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_763 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4152 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4157 fit),
    True.intro⟩

theorem seat93_4163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 18 (tr a (-3,7)) (tr a (-6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,7)) (t:=(-5,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_653 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4160 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4162 fit),
    True.intro⟩

theorem seat93_4169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_4172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-4,9)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_4176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (-7,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_4215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 18 (tr a (-2,10)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2973 fit),
    True.intro⟩

theorem seat93_4218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 18 (tr a (-1,10)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4216 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4217 fit),
    True.intro⟩

theorem seat93_4221 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 18 (tr a (-4,10)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1564 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1565 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1657 fit),
    True.intro⟩

theorem seat93_4263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-4,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_4285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 18 (tr a (-5,6)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4266 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4284 fit),
    True.intro⟩

theorem seat93_4302 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 18 (tr a (-7,6)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4286 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4287 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4301 fit),
    True.intro⟩

theorem seat93_4321 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(4,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    True.intro⟩

theorem seat93_4329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 18 (tr a (0,6)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(4,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    True.intro⟩

theorem seat93_4336 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 18 (tr a (-3,5)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(4,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4094 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2311 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3698 fit),
    True.intro⟩

theorem seat93_4396 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 18 (tr a (-7,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4339 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4395 fit),
    True.intro⟩

theorem seat93_4407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 18 (tr a (-2,6)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(4,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4094 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2311 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3698 fit),
    True.intro⟩

theorem seat93_4413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,12⟩) :
    Win n 18 (tr a (-3,8)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4408 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4409 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2616 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2617 fit),
    True.intro⟩

theorem seat93_4423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 18 (tr a (-7,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4339 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4395 fit),
    True.intro⟩

theorem seat93_4427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,10⟩) :
    Win n 18 (tr a (-4,5)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,6)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4426 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4266 fit),
    True.intro⟩

theorem seat93_4428 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 18 (tr a (-6,5)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4266 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4284 fit),
    True.intro⟩

theorem seat93_4431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,8⟩) :
    Win n 18 (tr a (-7,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4339 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4395 fit),
    True.intro⟩

theorem seat93_4504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 18 (tr a (-9,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4432 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4503 fit),
    True.intro⟩

theorem seat93_4542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,8⟩) :
    Win n 18 (tr a (-8,3)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,3)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4510 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4541 fit),
    True.intro⟩

theorem seat93_4584 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,13⟩) :
    Win n 18 (tr a (-5,9)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1766 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1767 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2213 fit),
    True.intro⟩

theorem seat93_4669 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 18 (tr a (-7,9)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4586 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4668 fit),
    True.intro⟩

theorem seat93_4678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 18 (tr a (-2,10)) (tr a (-1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2973 fit),
    True.intro⟩

theorem seat93_4773 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 18 (tr a (-4,10)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,10)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4679 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4680 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4772 fit),
    True.intro⟩

theorem seat93_4783 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (-1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_4785 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 18 (tr a (-4,9)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,9)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3339 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3340 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3341 fit),
    True.intro⟩

theorem seat93_4842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (0,11)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4831 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4841 fit),
    True.intro⟩

theorem seat93_4846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (-1,11)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4843 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4845 fit),
    True.intro⟩

theorem seat93_5005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 18 (tr a (-1,10)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(1,6)) (children:=[(-1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5004 fit),
    True.intro⟩

theorem seat93_5008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (-2,11)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4995 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5002 fit),
    True.intro⟩

#print axioms seat93_5008

end OMA.S_oeis_a225551.SolUpper93
