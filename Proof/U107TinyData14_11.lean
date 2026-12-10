import U107TinyData14_03
import U107TinyData14_06
import U91Base
import U93Rows1100
import U93Rows1101
import U93Rows1103

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_506 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-8,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1211 g))

theorem tinyNode107_14_507 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2256 g))

theorem tinyNode107_14_508 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(3,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_301 room, tinyNode107_14_302 room, tinyNode107_14_303 room, tinyNode107_14_304 room, True.intro⟩

theorem tinyNode107_14_509 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-5,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_1846 g))

theorem tinyNode107_14_510 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-5,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_1855 g))

theorem tinyNode107_14_511 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-5,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5159 g))

theorem tinyNode107_14_512 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-5,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5429 g))

theorem tinyNode107_14_513 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-5,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5430 g))

theorem tinyNode107_14_514 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3182 g))

theorem tinyNode107_14_515 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-4,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3183 g))

theorem tinyNode107_14_516 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-4,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5025 g))

theorem tinyNode107_14_517 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-4,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5026 g))

theorem tinyNode107_14_518 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-4,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5284 g))

theorem tinyNode107_14_519 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-4,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5285 g))

theorem tinyNode107_14_520 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3358 g))

theorem tinyNode107_14_521 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3121 g))

theorem tinyNode107_14_522 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3356 g))

theorem tinyNode107_14_523 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3357 g))

theorem tinyNode107_14_524 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3064 g))

theorem tinyNode107_14_525 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-2,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5040 g))

theorem tinyNode107_14_526 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3057 g))

theorem tinyNode107_14_527 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-6,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3058 g))

theorem tinyNode107_14_528 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-2,3)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5046 g))

theorem tinyNode107_14_529 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-2,3)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5047 g))

theorem tinyNode107_14_530 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3100 g))

theorem tinyNode107_14_531 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (-1,2)) (tr a (-4,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-4) (m:=true) (c:=⟨-10,3,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5058 g))

theorem tinyNode107_14_532 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (1,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5053 g))

theorem tinyNode107_14_533 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (1,2)) (tr a (4,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=4) (m:=false) (c:=⟨-10,3,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5058 g))

theorem tinyNode107_14_534 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (1,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3096 g))

theorem tinyNode107_14_535 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (1,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-6,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5089 g))

theorem tinyNode107_14_536 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3092 g))

theorem tinyNode107_14_537 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (2,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5046 g))

theorem tinyNode107_14_538 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (2,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5047 g))

theorem tinyNode107_14_539 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3057 g))

theorem tinyNode107_14_540 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-6,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3058 g))

theorem tinyNode107_14_541 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (2,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5040 g))

theorem tinyNode107_14_542 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3064 g))

theorem tinyNode107_14_543 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(-4,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_154 room) (by decide)), tinyNode107_14_307 room, (liftBudget (tinyNode107_14_155 room) (by decide)), tinyNode107_14_308 room, tinyNode107_14_309 room, True.intro⟩

theorem tinyNode107_14_544 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (3,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-8,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5303 g))

theorem tinyNode107_14_545 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3356 g))

theorem tinyNode107_14_546 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3121 g))

theorem tinyNode107_14_547 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,9)) (tr a (3,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(-3,2))
    (children:=[(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_311 room, (liftBudget (tinyNode107_14_157 room) (by decide)), tinyNode107_14_312 room, tinyNode107_14_313 room, True.intro⟩

theorem tinyNode107_14_548 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (-5,2)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-3) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5402 g))

theorem tinyNode107_14_549 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (-5,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5150 g))

theorem tinyNode107_14_550 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (-5,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5401 g))

theorem tinyNode107_14_551 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (-4,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5586 g))

#print axioms tinyNode107_14_551
end OMA.S_oeis_a225551.SolUpper107
