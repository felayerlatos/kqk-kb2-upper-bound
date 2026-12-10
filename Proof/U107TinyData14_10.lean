import U107TinyData14_02
import U107TinyData14_04
import U107TinyData14_05
import U107TinyData14_06
import U91Base
import U93Rows1100
import U93Rows1101
import U93Rows1103
import U96Foot1100

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_460 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (1,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-6,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3058 g))

theorem tinyNode107_14_461 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3064 g))

theorem tinyNode107_14_462 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (2,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-3) (m:=true) (c:=⟨-8,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5303 g))

theorem tinyNode107_14_463 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (2,3)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-3) (m:=true) (c:=⟨-8,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5304 g))

theorem tinyNode107_14_464 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (2,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3356 g))

theorem tinyNode107_14_465 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (2,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3357 g))

theorem tinyNode107_14_466 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3121 g))

theorem tinyNode107_14_467 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3122 g))

theorem tinyNode107_14_468 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,9)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_123 room) (by decide)), tinyNode107_14_254 room, (liftBudget (tinyNode107_14_124 room) (by decide)), True.intro⟩

theorem tinyNode107_14_469 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (-6,2)) (tr a (-4,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-4) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5402 g))

theorem tinyNode107_14_470 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (-6,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5401 g))

theorem tinyNode107_14_471 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (-5,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5081 g))

theorem tinyNode107_14_472 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (-4,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5258 g))

theorem tinyNode107_14_473 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (-4,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3350 g))

theorem tinyNode107_14_474 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (1,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5034 g))

theorem tinyNode107_14_475 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (1,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5035 g))

theorem tinyNode107_14_476 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (1,2)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(1,2))
    (children:=[(-2,0),(-2,1),(0,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_105 room) (by decide)), tinyNode107_14_220 room, (liftBudget (tinyNode107_14_106 room) (by decide)), True.intro⟩

theorem tinyNode107_14_477 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (1,4)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=10) (u:=(-1,10)) (t:=(1,1))
    (children:=[(-3,0),(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_266 room, (liftBudget (tinyNode107_14_128 room) (by decide)), True.intro⟩

theorem tinyNode107_14_478 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-1,10)) (t:=(-2,1))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_264 room, True.intro⟩

theorem tinyNode107_14_479 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3350 g))

theorem tinyNode107_14_480 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5585 g))

theorem tinyNode107_14_481 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5081 g))

theorem tinyNode107_14_482 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5586 g))

theorem tinyNode107_14_483 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (3,4)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=10) (u:=(-1,10)) (t:=(0,1))
    (children:=[(-3,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_265 room, True.intro⟩

theorem tinyNode107_14_484 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (4,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5401 g))

theorem tinyNode107_14_485 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (4,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5150 g))

theorem tinyNode107_14_486 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (4,2)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5402 g))

theorem tinyNode107_14_487 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (6,2)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-10,5,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5440 g))

theorem tinyNode107_14_488 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,10)) (tr a (6,2)) (tr a (4,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=4) (m:=false) (c:=⟨-10,3,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5442 g))

theorem tinyNode107_14_489 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,11)) (tr a (1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-11,2,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5371 g))

theorem tinyNode107_14_490 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,11)) (tr a (2,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-1,11)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_283 room, True.intro⟩

theorem tinyNode107_14_491 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,7)) (tr a (0,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-6,8,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_790 g))

theorem tinyNode107_14_492 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,7)) (tr a (0,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-6,8,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_790 g))

theorem tinyNode107_14_493 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-8,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1043 g))

theorem tinyNode107_14_494 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-7,7,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1044 g))

theorem tinyNode107_14_495 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-7,7,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1605 g))

theorem tinyNode107_14_496 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-7,7,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1606 g))

theorem tinyNode107_14_497 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-7,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1578 g))

theorem tinyNode107_14_498 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1579 g))

theorem tinyNode107_14_499 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-3,3))
    (children:=[(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_290 room, tinyNode107_14_291 room, tinyNode107_14_292 room, tinyNode107_14_293 room, True.intro⟩

theorem tinyNode107_14_500 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1578 g))

theorem tinyNode107_14_501 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (2,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1579 g))

theorem tinyNode107_14_502 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_294 room, tinyNode107_14_295 room, tinyNode107_14_296 room, True.intro⟩

theorem tinyNode107_14_503 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3072 g))

theorem tinyNode107_14_504 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3073 g))

theorem tinyNode107_14_505 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1685 g))

#print axioms tinyNode107_14_505
end OMA.S_oeis_a225551.SolUpper107
