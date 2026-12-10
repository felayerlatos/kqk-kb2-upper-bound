import U91HighGraph04

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 5 (tr a (-5,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_392 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_88 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_393 fit),
    True.intro⟩

theorem highSeat91_501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,3)) (children:=[(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_499 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_500 fit),
    True.intro⟩

theorem highSeat91_502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_497 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_500 fit),
    True.intro⟩

theorem highSeat91_503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-6,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,4)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_494 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_500 fit),
    True.intro⟩

theorem highSeat91_504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-6,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_494 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_495 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_499 fit),
    True.intro⟩

theorem highSeat91_505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 9 (tr a (-5,5)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_502 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_503 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_504 fit),
    True.intro⟩

theorem highSeat91_506 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 9 (tr a (-5,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_498 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_504 fit),
    True.intro⟩

theorem highSeat91_507 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,5⟩) :
    Win n 8 (tr a (-6,5)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_501 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_502 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_503 fit),
    True.intro⟩

theorem highSeat91_508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 9 (tr a (-6,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_390 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_136 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_396 fit),
    True.intro⟩

theorem highSeat91_509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 10 (tr a (-6,5)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,5)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_505 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_506 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_507 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_508 fit),
    True.intro⟩

theorem highSeat91_510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 9 (tr a (-5,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_120 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_325 fit),
    True.intro⟩

theorem highSeat91_511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-4,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_497 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_493 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_494 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_495 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_499 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_500 fit),
    True.intro⟩

theorem highSeat91_512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 7 (tr a (-5,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_494 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_495 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_499 fit),
    True.intro⟩

theorem highSeat91_513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,5⟩) :
    Win n 9 (tr a (-6,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_511 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_390 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_325 fit),
    True.intro⟩

theorem highSeat91_514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,5⟩) :
    Win n 10 (tr a (-6,5)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_506 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_510 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_513 fit),
    True.intro⟩

theorem highSeat91_515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 11 (tr a (-5,5)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,5)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_269 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_509 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_514 fit),
    True.intro⟩

theorem highSeat91_516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_268 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_269 fit),
    True.intro⟩

theorem highSeat91_517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 3 (tr a (0,4)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_72 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_74 fit),
    True.intro⟩

theorem highSeat91_518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-2,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_74 fit),
    True.intro⟩

theorem highSeat91_519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_517 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_518 fit),
    True.intro⟩

theorem highSeat91_520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 4 (tr a (-2,4)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_191 fit),
    True.intro⟩

theorem highSeat91_521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_193 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_90 fit),
    True.intro⟩

theorem highSeat91_522 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_519 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_520 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_521 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_247 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_237 fit),
    True.intro⟩

theorem highSeat91_523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_72 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_74 fit),
    True.intro⟩

theorem highSeat91_524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-3,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_74 fit),
    True.intro⟩

theorem highSeat91_525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_523 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_524 fit),
    True.intro⟩

theorem highSeat91_526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_65 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_18 fit),
    True.intro⟩

theorem highSeat91_527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_65 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_18 fit),
    True.intro⟩

theorem highSeat91_528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_16 fit),
    True.intro⟩

theorem highSeat91_529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_526 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_527 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_357 fit),
    True.intro⟩

theorem highSeat91_530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_201 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_356 fit),
    True.intro⟩

theorem highSeat91_531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_530 fit),
    True.intro⟩

theorem highSeat91_532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-3,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_529 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_531 fit),
    True.intro⟩

theorem highSeat91_533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 2 (tr a (-3,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_17 fit),
    True.intro⟩

theorem highSeat91_534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 3 (tr a (-2,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_533 fit),
    True.intro⟩

theorem highSeat91_535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_534 fit),
    True.intro⟩

theorem highSeat91_536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_80 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_81 fit),
    True.intro⟩

theorem highSeat91_537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_76 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_81 fit),
    True.intro⟩

theorem highSeat91_538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 6 (tr a (-4,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_535 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_536 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_537 fit),
    True.intro⟩

theorem highSeat91_539 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_157 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_158 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_165 fit),
    True.intro⟩

theorem highSeat91_540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(3,4)) (children:=[(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_322 fit),
    True.intro⟩

theorem highSeat91_541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 6 (tr a (-5,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_321 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_322 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_323 fit),
    True.intro⟩

theorem highSeat91_542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 7 (tr a (-4,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_539 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_541 fit),
    True.intro⟩

theorem highSeat91_543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_522 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_285 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_538 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_248 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_542 fit),
    True.intro⟩

theorem highSeat91_544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_104 fit),
    True.intro⟩

theorem highSeat91_545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_285 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_544 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_542 fit),
    True.intro⟩

theorem highSeat91_546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 8 (tr a (-5,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_532 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_244 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_538 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_542 fit),
    True.intro⟩

theorem highSeat91_547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 9 (tr a (-5,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_545 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_546 fit),
    True.intro⟩

theorem highSeat91_548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 11 (tr a (-5,5)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_516 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_468 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_547 fit),
    True.intro⟩

theorem highSeat91_549 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 12 (tr a (-4,5)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(0,6)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_484 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_62 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_515 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_548 fit),
    True.intro⟩

theorem highSeat91_550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (-4,5)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_254 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_100 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_271 fit),
    True.intro⟩

theorem highSeat91_551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 13 (tr a (-3,5)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,5)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_98 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_479 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_549 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_550 fit),
    True.intro⟩

theorem highSeat91_552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_62 fit),
    True.intro⟩

theorem highSeat91_553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 13 (tr a (-2,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_223 fit),
    True.intro⟩

theorem highSeat91_554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 11 (tr a (-3,5)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,5)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_466 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_468 fit),
    True.intro⟩

theorem highSeat91_555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-3,5)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_552 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_553 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_554 fit),
    True.intro⟩

theorem highSeat91_556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 15 (tr a (-2,5)) (tr a (-1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(0,8)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_551 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_555 fit),
    True.intro⟩

theorem highSeat91_557 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,5⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_30 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_36 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_56 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_40 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_41 fit),
    True.intro⟩

theorem highSeat91_558 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 5 (tr a (-1,4)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_39 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_56 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_41 fit),
    True.intro⟩

theorem highSeat91_559 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_557 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_42 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_46 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_94 fit),
    True.intro⟩

theorem highSeat91_560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    True.intro⟩

theorem highSeat91_561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_65 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_18 fit),
    True.intro⟩

theorem highSeat91_562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,5)) (children:=[(-1,0),(-1,1),(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_31 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_32 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_35 fit),
    True.intro⟩

theorem highSeat91_563 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-2,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_558 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_57 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_94 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_557 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_46 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_93 fit),
    True.intro⟩

theorem highSeat91_564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-2,5)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_57 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_94 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_42 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_93 fit),
    True.intro⟩

theorem highSeat91_565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_559 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_560 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_564 fit),
    True.intro⟩

theorem highSeat91_566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 6 (tr a (0,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_42 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_46 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_57 fit),
    True.intro⟩

theorem highSeat91_567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-1,5)) (children:=[(0,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_566 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_564 fit),
    True.intro⟩

theorem highSeat91_568 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_565 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_565 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    True.intro⟩

theorem highSeat91_569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    True.intro⟩

theorem highSeat91_570 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 8 (tr a (0,5)) (tr a (4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_563 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_564 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_560 fit),
    True.intro⟩

theorem highSeat91_571 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 8 (tr a (0,5)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_564 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_566 fit),
    True.intro⟩

theorem highSeat91_572 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_570 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_571 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_262 fit),
    True.intro⟩

theorem highSeat91_573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_232 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_233 fit),
    True.intro⟩

theorem highSeat91_574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_568 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_569 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_572 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_573 fit),
    True.intro⟩

theorem highSeat91_575 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(3,5)) (children:=[(-1,3),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_268 fit),
    True.intro⟩

theorem highSeat91_576 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_95 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_96 fit),
    True.intro⟩

theorem highSeat91_577 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_572 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_575 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_576 fit),
    True.intro⟩

theorem highSeat91_578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_574 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_577 fit),
    True.intro⟩

theorem highSeat91_579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-3,7)) (children:=[(-1,2),(-1,3),(0,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_446 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_447 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_434 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_433 fit),
    True.intro⟩

theorem highSeat91_580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 6 (tr a (0,4)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-1,4)) (children:=[(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_148 fit),
    True.intro⟩

theorem highSeat91_581 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,7⟩) :
    Win n 4 (tr a (0,3)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-1,3)) (children:=[(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_43 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_44 fit),
    True.intro⟩

theorem highSeat91_582 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_199 fit),
    True.intro⟩

theorem highSeat91_583 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-3,3)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_357 fit),
    True.intro⟩

theorem highSeat91_584 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 6 (tr a (-2,3)) (tr a (-5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(0,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_582 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_583 fit),
    True.intro⟩

theorem highSeat91_585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,7,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_585 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,7,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_586 fit),
    True.intro⟩

theorem highSeat91_588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,2⟩) :
    Win n 3 (tr a (-3,2)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_355 fit),
    True.intro⟩

theorem highSeat91_589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,3⟩) :
    Win n 4 (tr a (-3,3)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,7,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_586 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_588 fit),
    True.intro⟩

theorem highSeat91_590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,7⟩) :
    Win n 5 (tr a (-2,3)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,8,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_587 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_589 fit),
    True.intro⟩

theorem highSeat91_591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 5 (tr a (-2,3)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_19 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_102 fit),
    True.intro⟩

theorem highSeat91_592 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,7⟩) :
    Win n 6 (tr a (-2,3)) (tr a (-5,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_420 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_421 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_590 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_591 fit),
    True.intro⟩

theorem highSeat91_593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,7⟩) :
    Win n 7 (tr a (-2,4)) (tr a (-4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,3)) (t:=(-4,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_417 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_581 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_415 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_584 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_592 fit),
    True.intro⟩

theorem highSeat91_594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,3)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_70 fit),
    True.intro⟩

theorem highSeat91_595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_15 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_14 fit),
    True.intro⟩

theorem highSeat91_596 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,8⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_595 fit),
    True.intro⟩

theorem highSeat91_597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,2⟩) :
    Win n 1 (tr a (0,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_598 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_597 fit),
    True.intro⟩

theorem highSeat91_599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,8⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_595 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_598 fit),
    True.intro⟩

#print axioms highSeat91_599

end OMA.S_oeis_a225551.SolUpper91
