import U107TinyData14_00
import U107TinyData14_03
import U107TinyData14_07
import U91Base
import U93Rows1100
import U93Rows1101
import U93Rows1103
import U96Foot1102

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_552 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (-4,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5081 g))

theorem tinyNode107_14_553 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5258 g))

theorem tinyNode107_14_554 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3350 g))

theorem tinyNode107_14_555 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (-3,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-9,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5216 g))

theorem tinyNode107_14_556 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5034 g))

theorem tinyNode107_14_557 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5035 g))

theorem tinyNode107_14_558 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (3,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5216 g))

theorem tinyNode107_14_559 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,9,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5257 g))

theorem tinyNode107_14_560 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3350 g))

theorem tinyNode107_14_561 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5258 g))

theorem tinyNode107_14_562 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (3,4)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=10) (u:=(0,10)) (t:=(0,1))
    (children:=[(-3,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_331 room, True.intro⟩

theorem tinyNode107_14_563 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (4,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5081 g))

theorem tinyNode107_14_564 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (4,2)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5586 g))

theorem tinyNode107_14_565 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (5,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5401 g))

theorem tinyNode107_14_566 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,10)) (tr a (5,2)) (tr a (3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5402 g))

theorem tinyNode107_14_567 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,11)) (tr a (1,1)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-11,2,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5367 g))

theorem tinyNode107_14_568 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,11)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-11,2,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5371 g))

theorem tinyNode107_14_569 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,11)) (tr a (2,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(0,11)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_343 room, True.intro⟩

theorem tinyNode107_14_570 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (0,11)) (tr a (3,1)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=10) (u:=(0,11)) (t:=(-3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_342 room, True.intro⟩

theorem tinyNode107_14_571 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,7)) (tr a (2,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-6,8,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1577 g))

theorem tinyNode107_14_572 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,7)) (tr a (3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(1,7)) (t:=(-2,1))
    (children:=[(0,0),(0,2),(1,0),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_10 room) (by decide)), tinyNode107_14_345 room, (liftBudget (tinyNode107_14_11 room) (by decide)), tinyNode107_14_346 room, True.intro⟩

theorem tinyNode107_14_573 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,8)) (tr a (2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-6,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2744 g))

theorem tinyNode107_14_574 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,8)) (tr a (2,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2748 g))

theorem tinyNode107_14_575 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,8)) (tr a (2,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,5,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2806 g))

theorem tinyNode107_14_576 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,8)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(1,8)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_349 room, tinyNode107_14_350 room, tinyNode107_14_351 room, True.intro⟩

theorem tinyNode107_14_577 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,8)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2250 g))

theorem tinyNode107_14_578 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,8)) (tr a (3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2253 g))

theorem tinyNode107_14_579 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,8)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-7,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1578 g))

theorem tinyNode107_14_580 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,8)) (tr a (3,5)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-8,5,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2801 g))

theorem tinyNode107_14_581 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,8)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(1,8)) (t:=(3,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_354 room, tinyNode107_14_355 room, tinyNode107_14_356 room, tinyNode107_14_357 room, True.intro⟩

theorem tinyNode107_14_582 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5027 g))

theorem tinyNode107_14_583 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3182 g))

theorem tinyNode107_14_584 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5025 g))

theorem tinyNode107_14_585 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5026 g))

theorem tinyNode107_14_586 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (-3,3)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5284 g))

theorem tinyNode107_14_587 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3123 g))

theorem tinyNode107_14_588 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3121 g))

theorem tinyNode107_14_589 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3122 g))

theorem tinyNode107_14_590 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3076 g))

theorem tinyNode107_14_591 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (0,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-9,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2987 g))

theorem tinyNode107_14_592 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5053 g))

theorem tinyNode107_14_593 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3096 g))

theorem tinyNode107_14_594 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3092 g))

theorem tinyNode107_14_595 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(1,9)) (t:=(0,2))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_363 room, (liftBudget (tinyNode107_14_183 room) (by decide)), True.intro⟩

theorem tinyNode107_14_596 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-9,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2987 g))

theorem tinyNode107_14_597 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,9)) (tr a (3,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(1,9)) (t:=(-3,2))
    (children:=[(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_360 room, (liftBudget (tinyNode107_14_180 room) (by decide)), (liftBudget (tinyNode107_14_181 room) (by decide)), tinyNode107_14_361 room, True.intro⟩

#print axioms tinyNode107_14_597
end OMA.S_oeis_a225551.SolUpper107
