import U92Receivers
import U93Rows0900
import U93Rows1000
import U93Rows1001
import U93Rows1100
import U93Rows1101
import U93Rows1200
import U93Rows1201

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_20 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 13 (tr a (-3,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_15 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_18 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_19 fit),
    True.intro⟩

theorem seat93_27 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 13 (tr a (-1,4)) (tr a (5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(5,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_24 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_26 fit),
    True.intro⟩

theorem seat93_33 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 13 (tr a (-3,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_15 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_18 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_19 fit),
    True.intro⟩

theorem seat93_66 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 13 (tr a (-4,5)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_191 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_192 fit),
    True.intro⟩

theorem seat93_83 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 13 (tr a (-3,7)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_214 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_76 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_82 fit),
    True.intro⟩

theorem seat93_89 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 13 (tr a (-3,7)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_214 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_76 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_909 fit),
    True.intro⟩

theorem seat93_141 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 13 (tr a (-2,6)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_113 fit),
    True.intro⟩

theorem seat93_155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 13 (tr a (-2,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,4)) (t:=(2,7)) (children:=[(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_121 fit),
    True.intro⟩

theorem seat93_157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 13 (tr a (-4,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,8)) (children:=[(-1,4),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_480 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_231 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_248 fit),
    True.intro⟩

theorem seat93_270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_250 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_499 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_268 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_269 fit),
    True.intro⟩

theorem seat93_281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 13 (tr a (-2,7)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat93_364 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 13 (tr a (-4,6)) (tr a (-4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_179 fit),
    True.intro⟩

theorem seat93_405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 13 (tr a (-3,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_15 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_18 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_19 fit),
    True.intro⟩

theorem seat93_407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 13 (tr a (-2,4)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,4)) (t:=(2,7)) (children:=[(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_542 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_14 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_126 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_121 fit),
    True.intro⟩

theorem seat93_408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 13 (tr a (-4,4)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_329 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_453 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_573 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 13 (tr a (-4,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 13 (tr a (-4,6)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,5)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_163 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_415 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_356 fit),
    True.intro⟩

theorem seat93_417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 13 (tr a (-4,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_177 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_179 fit),
    True.intro⟩

theorem seat93_425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 13 (tr a (-2,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,4)) (t:=(2,7)) (children:=[(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_121 fit),
    True.intro⟩

theorem seat93_428 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 13 (tr a (-5,4)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_426 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_329 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_427 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 13 (tr a (-5,4)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_453 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_573 fit),
    True.intro⟩

theorem seat93_438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 13 (tr a (-2,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,4)) (t:=(2,7)) (children:=[(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_121 fit),
    True.intro⟩

theorem seat93_440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 13 (tr a (-4,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 13 (tr a (-5,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_453 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_573 fit),
    True.intro⟩

theorem seat93_456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 13 (tr a (-4,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 13 (tr a (-5,3)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_453 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_573 fit),
    True.intro⟩

theorem seat93_467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 13 (tr a (-6,3)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_426 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_329 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_427 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,9⟩) :
    Win n 13 (tr a (-4,4)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 13 (tr a (-5,4)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_453 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_573 fit),
    True.intro⟩

theorem seat93_572 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 13 (tr a (-2,7)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 13 (tr a (-3,7)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_214 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_76 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_82 fit),
    True.intro⟩

theorem seat93_595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 13 (tr a (-4,5)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_594 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_192 fit),
    True.intro⟩

theorem seat93_606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 13 (tr a (-4,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_612 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 13 (tr a (-5,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_627 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 13 (tr a (-3,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_15 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_18 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_19 fit),
    True.intro⟩

theorem seat93_631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 13 (tr a (-4,3)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_132 fit),
    True.intro⟩

theorem seat93_638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 13 (tr a (-3,6)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,6)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_320 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_636 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_363 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_637 fit),
    True.intro⟩

theorem seat93_654 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat93_655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (-3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (-2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 13 (tr a (-4,7)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_754 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_756 fit),
    True.intro⟩

theorem seat93_779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 13 (tr a (-4,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_179 fit),
    True.intro⟩

theorem seat93_977 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 13 (tr a (-6,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_787 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_976 fit),
    True.intro⟩

theorem seat93_1151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 13 (tr a (-2,8)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1054 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1140 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1150 fit),
    True.intro⟩

theorem seat93_1154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 13 (tr a (-2,8)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(4,7)) (children:=[(-1,5),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1152 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_754 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_755 fit),
    True.intro⟩

theorem seat93_1207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-3,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1206 fit),
    True.intro⟩

theorem seat93_1208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 13 (tr a (-4,8)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_214 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_76 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_909 fit),
    True.intro⟩

theorem seat93_1254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-2,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1225 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1253 fit),
    True.intro⟩

theorem seat93_1256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(3,7)) (children:=[(-1,5),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1255 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_586 fit),
    True.intro⟩

theorem seat93_1264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 13 (tr a (-3,8)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1260 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1261 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1262 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1263 fit),
    True.intro⟩

theorem seat93_1265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 13 (tr a (-3,8)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(4,7)) (children:=[(-1,5),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1152 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_754 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_755 fit),
    True.intro⟩

theorem seat93_1326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-4,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1262 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1325 fit),
    True.intro⟩

theorem seat93_1327 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 13 (tr a (-5,8)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_754 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_756 fit),
    True.intro⟩

theorem seat93_1330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat93_1332 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(3,7)) (children:=[(-1,5),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1255 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_586 fit),
    True.intro⟩

theorem seat93_1352 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-3,8)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1206 fit),
    True.intro⟩

theorem seat93_1353 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_1423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-4,8)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_507 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_1438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 13 (tr a (-3,7)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_214 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_76 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_909 fit),
    True.intro⟩

theorem seat93_1447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 13 (tr a (-5,7)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_179 fit),
    True.intro⟩

theorem seat93_1450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_1451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 13 (tr a (-4,7)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_754 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_756 fit),
    True.intro⟩

theorem seat93_1546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_1556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,4)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,4)) (children:=[(-1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1555 fit),
    True.intro⟩

theorem seat93_1559 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_1609 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1584 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1604 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1608 fit),
    True.intro⟩

theorem seat93_1610 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1608 fit),
    True.intro⟩

theorem seat93_1637 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1611 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1612 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1636 fit),
    True.intro⟩

theorem seat93_1639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_1641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (-2,9)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1584 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1604 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1608 fit),
    True.intro⟩

theorem seat93_1642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (-2,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1608 fit),
    True.intro⟩

theorem seat93_1644 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 13 (tr a (-4,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1604 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1608 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1643 fit),
    True.intro⟩

theorem seat93_1647 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_466 fit),
    True.intro⟩

theorem seat93_1649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1225 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1253 fit),
    True.intro⟩

theorem seat93_1650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_1651 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 13 (tr a (-3,8)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1260 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1261 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1262 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1263 fit),
    True.intro⟩

theorem seat93_1674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1584 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1604 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1608 fit),
    True.intro⟩

theorem seat93_1675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1608 fit),
    True.intro⟩

theorem seat93_1690 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1688 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_466 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1689 fit),
    True.intro⟩

theorem seat93_1709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 13 (tr a (-3,9)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1054 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1708 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1150 fit),
    True.intro⟩

theorem seat93_1710 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 13 (tr a (-3,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1054 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1140 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1150 fit),
    True.intro⟩

theorem seat93_1758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1708 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1150 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1757 fit),
    True.intro⟩

theorem seat93_1826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-5,8)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1809 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1810 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1825 fit),
    True.intro⟩

theorem seat93_1884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1863 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1883 fit),
    True.intro⟩

theorem seat93_1888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1885 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1886 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1171 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1887 fit),
    True.intro⟩

theorem seat93_1919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 13 (tr a (-4,9)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1902 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1260 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1261 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1263 fit),
    True.intro⟩

theorem seat93_1920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 13 (tr a (-4,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1260 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1261 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1262 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1263 fit),
    True.intro⟩

theorem seat93_1937 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 13 (tr a (-6,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1918 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1263 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1936 fit),
    True.intro⟩

theorem seat93_1980 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 13 (tr a (-7,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1939 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1940 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1979 fit),
    True.intro⟩

theorem seat93_2046 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-6,8)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2015 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2045 fit),
    True.intro⟩

theorem seat93_2067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-6,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-6,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2059 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2066 fit),
    True.intro⟩

theorem seat93_2068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-6,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1809 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1810 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1825 fit),
    True.intro⟩

theorem seat93_2090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-5,8)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1809 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1810 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1825 fit),
    True.intro⟩

theorem seat93_2099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 13 (tr a (-5,8)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2091 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2098 fit),
    True.intro⟩

theorem seat93_2109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,12⟩) :
    Win n 13 (tr a (-6,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1814 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2108 fit),
    True.intro⟩

theorem seat93_2146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 13 (tr a (-7,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2110 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2145 fit),
    True.intro⟩

theorem seat93_2180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-8,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-8,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2167 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2179 fit),
    True.intro⟩

theorem seat93_2195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-8,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-7,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2181 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2185 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2194 fit),
    True.intro⟩

theorem seat93_2209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,12⟩) :
    Win n 13 (tr a (-10,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2202 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2194 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2208 fit),
    True.intro⟩

theorem seat93_2257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 13 (tr a (0,8)) (tr a (5,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2254 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2255 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2256 fit),
    True.intro⟩

theorem seat93_2258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 13 (tr a (0,8)) (tr a (5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_2259 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_2261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 13 (tr a (-1,8)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(4,7)) (children:=[(-1,5),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1152 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_754 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_755 fit),
    True.intro⟩

theorem seat93_2263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (-1,8)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1608 fit),
    True.intro⟩

theorem seat93_2282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_217 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_218 fit),
    True.intro⟩

theorem seat93_2317 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 13 (tr a (-4,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_191 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_192 fit),
    True.intro⟩

theorem seat93_2403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 13 (tr a (-6,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2402 fit),
    True.intro⟩

theorem seat93_2406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 13 (tr a (-6,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2402 fit),
    True.intro⟩

theorem seat93_2410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 13 (tr a (-6,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2402 fit),
    True.intro⟩

theorem seat93_2473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 13 (tr a (-8,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2472 fit),
    True.intro⟩

theorem seat93_2479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 13 (tr a (-8,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2472 fit),
    True.intro⟩

theorem seat93_2590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 13 (tr a (-10,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2578 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2589 fit),
    True.intro⟩

theorem seat93_2635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,12⟩) :
    Win n 13 (tr a (-6,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2624 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2634 fit),
    True.intro⟩

theorem seat93_2638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 13 (tr a (-5,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2091 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2098 fit),
    True.intro⟩

theorem seat93_2640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,12⟩) :
    Win n 13 (tr a (-6,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2624 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2634 fit),
    True.intro⟩

theorem seat93_2667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,12⟩) :
    Win n 13 (tr a (-8,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2193 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2643 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2666 fit),
    True.intro⟩

theorem seat93_2671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,12⟩) :
    Win n 13 (tr a (-6,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2624 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2634 fit),
    True.intro⟩

theorem seat93_2694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,12⟩) :
    Win n 13 (tr a (-7,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-7,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2033 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2693 fit),
    True.intro⟩

theorem seat93_2697 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,12⟩) :
    Win n 13 (tr a (-8,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2193 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2643 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2666 fit),
    True.intro⟩

theorem seat93_2709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,11⟩) :
    Win n 13 (tr a (-10,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2703 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2704 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2708 fit),
    True.intro⟩

theorem seat93_2727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1225 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1253 fit),
    True.intro⟩

theorem seat93_2776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2775 fit),
    True.intro⟩

theorem seat93_2780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-4,8)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2777 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2779 fit),
    True.intro⟩

theorem seat93_2781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-4,8)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1262 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1325 fit),
    True.intro⟩

theorem seat93_2804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,12⟩) :
    Win n 13 (tr a (0,8)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2801 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2802 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2803 fit),
    True.intro⟩

theorem seat93_2805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_2823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2822 fit),
    True.intro⟩

theorem seat93_2824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-2,8)) (children:=[(-1,4),(-1,5),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_231 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_248 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_481 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_480 fit),
    True.intro⟩

theorem seat93_2830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 13 (tr a (0,8)) (tr a (4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2802 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2801 fit),
    True.intro⟩

#print axioms seat93_2830

end OMA.S_oeis_a225551.SolUpper93
