import U92Receivers
import U93Rows0900
import U93Rows1000
import U93Rows1100
import U93Rows1101
import U93Rows1200
import U93Rows1201
import U93Rows1300
import U93Rows1301

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 14 (tr a (-1,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,4)) (t:=(-2,7)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_547 fit),
    True.intro⟩

theorem seat93_21 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 14 (tr a (-2,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,4)) (t:=(-2,7)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_14 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_20 fit),
    True.intro⟩

theorem seat93_30 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 14 (tr a (-1,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,4)) (t:=(4,7)) (children:=[(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_27 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_597 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    True.intro⟩

theorem seat93_36 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 14 (tr a (-2,5)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,5)) (t:=(1,8)) (children:=[(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_539 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_152 fit),
    True.intro⟩

theorem seat93_39 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 14 (tr a (-1,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    True.intro⟩

theorem seat93_67 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 14 (tr a (-3,5)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(-2,7)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_43 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_65 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_66 fit),
    True.intro⟩

theorem seat93_68 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 14 (tr a (-2,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    True.intro⟩

theorem seat93_72 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (6,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat93_90 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 14 (tr a (-3,7)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    True.intro⟩

theorem seat93_138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    True.intro⟩

theorem seat93_142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 14 (tr a (-3,6)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(1,9)) (children:=[(0,5),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_141 fit),
    True.intro⟩

theorem seat93_148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat93_159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 14 (tr a (-3,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    True.intro⟩

theorem seat93_271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 14 (tr a (-2,8)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_249 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_270 fit),
    True.intro⟩

theorem seat93_365 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 14 (tr a (-3,6)) (tr a (-4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(-3,7)) (children:=[(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_301 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_364 fit),
    True.intro⟩

theorem seat93_366 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (-4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_180 fit),
    True.intro⟩

theorem seat93_385 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (-5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_384 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_602 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_604 fit),
    True.intro⟩

theorem seat93_386 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (-5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_180 fit),
    True.intro⟩

theorem seat93_406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 14 (tr a (-3,4)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,4)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_2309 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_403 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_404 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_405 fit),
    True.intro⟩

theorem seat93_410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-3,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,4)) (t:=(-2,7)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_407 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_409 fit),
    True.intro⟩

theorem seat93_418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (7,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(0,5),(0,7),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_414 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_416 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_417 fit),
    True.intro⟩

theorem seat93_419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (7,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_417 fit),
    True.intro⟩

theorem seat93_430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 14 (tr a (-4,4)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,4)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_545 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_428 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_429 fit),
    True.intro⟩

theorem seat93_432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(0,5),(0,7),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_414 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_416 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_417 fit),
    True.intro⟩

theorem seat93_433 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_417 fit),
    True.intro⟩

theorem seat93_439 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-3,4)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_597 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_438 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_453 fit),
    True.intro⟩

theorem seat93_442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-4,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_180 fit),
    True.intro⟩

theorem seat93_453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 14 (tr a (-5,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_96 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_892 fit),
    True.intro⟩

theorem seat93_457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 14 (tr a (-5,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_456 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_892 fit),
    True.intro⟩

theorem seat93_464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 14 (tr a (-3,3)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_597 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_438 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_453 fit),
    True.intro⟩

theorem seat93_491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 14 (tr a (-3,7)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_508 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_490 fit),
    True.intro⟩

theorem seat93_500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 14 (tr a (-2,8)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_249 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_270 fit),
    True.intro⟩

theorem seat93_544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 14 (tr a (-3,6)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_384 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_602 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_604 fit),
    True.intro⟩

theorem seat93_569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 14 (tr a (-2,8)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_249 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_270 fit),
    True.intro⟩

theorem seat93_573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 14 (tr a (-3,8)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(-1,5),(0,5),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_571 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_896 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_572 fit),
    True.intro⟩

theorem seat93_589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 14 (tr a (-4,7)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_581 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_588 fit),
    True.intro⟩

theorem seat93_605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 14 (tr a (-4,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,4)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_545 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_428 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_429 fit),
    True.intro⟩

theorem seat93_607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 14 (tr a (-6,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_96 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_892 fit),
    True.intro⟩

theorem seat93_620 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 14 (tr a (-6,4)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-6,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_611 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_612 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_619 fit),
    True.intro⟩

theorem seat93_628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 14 (tr a (-4,3)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_626 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_627 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_452 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_612 fit),
    True.intro⟩

theorem seat93_634 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 14 (tr a (-6,3)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,3)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_630 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_631 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_633 fit),
    True.intro⟩

theorem seat93_639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_180 fit),
    True.intro⟩

theorem seat93_653 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat93_656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-3,7)) (tr a (-4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_508 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_699 fit),
    True.intro⟩

theorem seat93_657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 14 (tr a (-4,7)) (tr a (-5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_911 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_915 fit),
    True.intro⟩

theorem seat93_665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat93_758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 14 (tr a (-3,7)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(-2,7)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_668 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_757 fit),
    True.intro⟩

theorem seat93_759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 14 (tr a (-4,7)) (tr a (-4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_911 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_915 fit),
    True.intro⟩

theorem seat93_777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 14 (tr a (-4,6)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_414 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_776 fit),
    True.intro⟩

theorem seat93_978 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 14 (tr a (-5,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_778 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_977 fit),
    True.intro⟩

theorem seat93_989 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 14 (tr a (-2,8)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_988 fit),
    True.intro⟩

theorem seat93_1209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,8)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1151 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1207 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1208 fit),
    True.intro⟩

theorem seat93_1258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 14 (tr a (-3,8)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1257 fit),
    True.intro⟩

theorem seat93_1328 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-4,8)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1264 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1265 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1327 fit),
    True.intro⟩

theorem seat93_1331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_912 fit),
    True.intro⟩

theorem seat93_1334 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 14 (tr a (-4,8)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1207 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1333 fit),
    True.intro⟩

theorem seat93_1351 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_988 fit),
    True.intro⟩

theorem seat93_1424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,12⟩) :
    Win n 14 (tr a (-4,8)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1353 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1423 fit),
    True.intro⟩

theorem seat93_1425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 14 (tr a (-3,8)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1257 fit),
    True.intro⟩

theorem seat93_1426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 14 (tr a (-3,8)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_912 fit),
    True.intro⟩

theorem seat93_1427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 14 (tr a (-5,8)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_911 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_915 fit),
    True.intro⟩

theorem seat93_1437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat93_1448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 14 (tr a (-4,7)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,7)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1443 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_323 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1447 fit),
    True.intro⟩

theorem seat93_1452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 14 (tr a (-3,7)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1330 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1450 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1451 fit),
    True.intro⟩

theorem seat93_1557 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 14 (tr a (-1,8)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,4)) (children:=[(-1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1556 fit),
    True.intro⟩

theorem seat93_1560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,9)) (children:=[(-1,5),(-1,6),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1554 fit),
    True.intro⟩

theorem seat93_1638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1637 fit),
    True.intro⟩

theorem seat93_1640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1639 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_853 fit),
    True.intro⟩

theorem seat93_1645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1641 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1644 fit),
    True.intro⟩

theorem seat93_1652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 14 (tr a (-4,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1649 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1650 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1651 fit),
    True.intro⟩

theorem seat93_1691 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1690 fit),
    True.intro⟩

theorem seat93_1692 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1639 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_853 fit),
    True.intro⟩

theorem seat93_1759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 14 (tr a (-4,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1709 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1758 fit),
    True.intro⟩

theorem seat93_1762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,12⟩) :
    Win n 14 (tr a (-5,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1353 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1423 fit),
    True.intro⟩

theorem seat93_1768 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 14 (tr a (-4,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1709 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1758 fit),
    True.intro⟩

theorem seat93_1769 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-4,9)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1151 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1207 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1208 fit),
    True.intro⟩

theorem seat93_1827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-6,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,8)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1770 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1826 fit),
    True.intro⟩

theorem seat93_1829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,8)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1151 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1207 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1208 fit),
    True.intro⟩

theorem seat93_1831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 14 (tr a (-4,8)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1207 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1333 fit),
    True.intro⟩

theorem seat93_1901 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1884 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1888 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1900 fit),
    True.intro⟩

theorem seat93_1938 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1937 fit),
    True.intro⟩

theorem seat93_1982 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1937 fit),
    True.intro⟩

theorem seat93_1983 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-5,9)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1264 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1265 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1327 fit),
    True.intro⟩

theorem seat93_2047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-7,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-6,8)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1984 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1327 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2046 fit),
    True.intro⟩

theorem seat93_2089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-7,9)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-7,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2067 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2068 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2088 fit),
    True.intro⟩

theorem seat93_2147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-7,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-6,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2090 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2099 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2109 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2146 fit),
    True.intro⟩

theorem seat93_2210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 14 (tr a (-9,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2180 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2209 fit),
    True.intro⟩

theorem seat93_2262 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(4,7)) (children:=[(-1,4),(-1,5),(-1,6),(0,4),(0,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2257 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2260 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    True.intro⟩

theorem seat93_2264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(4,7)) (children:=[(-1,5),(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2263 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    True.intro⟩

theorem seat93_2266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 14 (tr a (-3,9)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_852 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2265 fit),
    True.intro⟩

theorem seat93_2268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-1,8)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,4)) (children:=[(-1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1556 fit),
    True.intro⟩

theorem seat93_2269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_988 fit),
    True.intro⟩

theorem seat93_2276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,12⟩) :
    Win n 14 (tr a (-2,9)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(4,7)) (children:=[(-1,4),(-1,5),(-1,6),(0,4),(0,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2257 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2260 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    True.intro⟩

theorem seat93_2277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 14 (tr a (-2,9)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(4,7)) (children:=[(-1,5),(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2263 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    True.intro⟩

theorem seat93_2278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1641 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1644 fit),
    True.intro⟩

theorem seat93_2279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 14 (tr a (-4,9)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1257 fit),
    True.intro⟩

theorem seat93_2283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,9)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2263 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2261 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2282 fit),
    True.intro⟩

theorem seat93_2284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1937 fit),
    True.intro⟩

theorem seat93_2311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 14 (tr a (-2,6)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    True.intro⟩

theorem seat93_2313 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 14 (tr a (-3,6)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_180 fit),
    True.intro⟩

theorem seat93_2404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 14 (tr a (-5,5)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2316 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2403 fit),
    True.intro⟩

theorem seat93_2408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 14 (tr a (-5,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2316 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2403 fit),
    True.intro⟩

theorem seat93_2474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 14 (tr a (-7,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2409 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2410 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2473 fit),
    True.intro⟩

theorem seat93_2477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 14 (tr a (-7,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2409 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2410 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2473 fit),
    True.intro⟩

theorem seat93_2591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,9⟩) :
    Win n 14 (tr a (-9,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2478 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2479 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2590 fit),
    True.intro⟩

theorem seat93_2618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 14 (tr a (-4,8)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1207 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1333 fit),
    True.intro⟩

theorem seat93_2639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 14 (tr a (-5,8)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,7)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1443 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_323 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1447 fit),
    True.intro⟩

theorem seat93_2668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,12⟩) :
    Win n 14 (tr a (-7,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2109 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2640 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2667 fit),
    True.intro⟩

theorem seat93_2695 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,12⟩) :
    Win n 14 (tr a (-7,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2109 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2640 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2667 fit),
    True.intro⟩

theorem seat93_2710 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,12⟩) :
    Win n 14 (tr a (-9,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2709 fit),
    True.intro⟩

theorem seat93_2782 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 14 (tr a (-3,8)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2776 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2781 fit),
    True.intro⟩

theorem seat93_2825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-1,8)) (children:=[(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2804 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2823 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2824 fit),
    True.intro⟩

theorem seat93_2827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-1,8)) (children:=[(0,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2824 fit),
    True.intro⟩

theorem seat93_2832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(3,7)) (children:=[(-1,4),(-1,5),(-1,6),(0,6),(1,4),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1639 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_853 fit),
    True.intro⟩

theorem seat93_2833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1690 fit),
    True.intro⟩

theorem seat93_2841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2840 fit),
    True.intro⟩

theorem seat93_2958 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-3,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-3,10)) (children:=[(-1,5),(-1,6),(0,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2917 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_859 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2957 fit),
    True.intro⟩

theorem seat93_2967 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 14 (tr a (-1,9)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(1,10)) (children:=[(-1,5),(-1,6),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2960 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2961 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2966 fit),
    True.intro⟩

theorem seat93_2968 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-3,5)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,9)) (children:=[(-1,5),(-1,6),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1554 fit),
    True.intro⟩

theorem seat93_3022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2981 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2997 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3018 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3021 fit),
    True.intro⟩

theorem seat93_3023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1637 fit),
    True.intro⟩

theorem seat93_3033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1637 fit),
    True.intro⟩

theorem seat93_3036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,12⟩) :
    Win n 14 (tr a (0,9)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(4,7)) (children:=[(-1,4),(-1,5),(-1,6),(0,4),(0,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2257 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2260 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    True.intro⟩

theorem seat93_3037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 14 (tr a (0,9)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(4,7)) (children:=[(-1,5),(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2263 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    True.intro⟩

theorem seat93_3041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3038 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3039 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3040 fit),
    True.intro⟩

theorem seat93_3049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (0,9)) (tr a (4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2997 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3044 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3048 fit),
    True.intro⟩

theorem seat93_3085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3084 fit),
    True.intro⟩

theorem seat93_3104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3101 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3102 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3103 fit),
    True.intro⟩

theorem seat93_3105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3038 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3039 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3040 fit),
    True.intro⟩

theorem seat93_3113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_988 fit),
    True.intro⟩

#print axioms seat93_3113

end OMA.S_oeis_a225551.SolUpper93
