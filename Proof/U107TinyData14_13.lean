import U107TinyData14_03
import U107TinyData14_04
import U107TinyData14_07
import U107TinyData14_08
import U91Base
import U93Rows1101
import U93Rows1102
import U93Rows1103

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_598 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (-4,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5150 g))

theorem tinyNode107_14_599 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5586 g))

theorem tinyNode107_14_600 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5081 g))

theorem tinyNode107_14_601 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (-3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5585 g))

theorem tinyNode107_14_602 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5258 g))

theorem tinyNode107_14_603 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (-1,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5034 g))

theorem tinyNode107_14_604 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (-1,2)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5035 g))

theorem tinyNode107_14_605 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (-1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(1,10)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_377 room, True.intro⟩

theorem tinyNode107_14_606 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (-1,4)) (tr a (2,0)) := by
  apply checkedMove91 (k:=10) (u:=(1,10)) (t:=(-1,1))
    (children:=[(1,0),(3,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_190 room) (by decide)), tinyNode107_14_373 room, True.intro⟩

theorem tinyNode107_14_607 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (2,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(1,10)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_377 room, True.intro⟩

theorem tinyNode107_14_608 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5034 g))

theorem tinyNode107_14_609 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5035 g))

theorem tinyNode107_14_610 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (3,2)) (tr a (1,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(3,2))
    (children:=[(0,0),(0,1),(2,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_163 room) (by decide)), tinyNode107_14_322 room, (liftBudget (tinyNode107_14_164 room) (by decide)), True.intro⟩

theorem tinyNode107_14_611 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(1,10)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_378 room, (liftBudget (tinyNode107_14_193 room) (by decide)), True.intro⟩

theorem tinyNode107_14_612 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (3,4)) (tr a (2,0)) := by
  apply checkedMove91 (k:=10) (u:=(1,10)) (t:=(0,1))
    (children:=[(3,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_376 room, True.intro⟩

theorem tinyNode107_14_613 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (3,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(1,10)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_378 room, (liftBudget (tinyNode107_14_193 room) (by decide)), True.intro⟩

theorem tinyNode107_14_614 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (5,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5585 g))

theorem tinyNode107_14_615 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,10)) (tr a (5,2)) (tr a (3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5586 g))

theorem tinyNode107_14_616 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,11)) (tr a (-3,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-11,2,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5384 g))

theorem tinyNode107_14_617 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,11)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-11,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5379 g))

theorem tinyNode107_14_618 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,11)) (tr a (2,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-11,2,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5367 g))

theorem tinyNode107_14_619 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,11)) (tr a (3,1)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=10) (u:=(1,11)) (t:=(-3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_383 room, True.intro⟩

theorem tinyNode107_14_620 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (1,11)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-11,2,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5371 g))

theorem tinyNode107_14_621 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,8)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4694 g))

theorem tinyNode107_14_622 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,8)) (tr a (3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4697 g))

theorem tinyNode107_14_623 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,8)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-6,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2744 g))

theorem tinyNode107_14_624 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,8)) (tr a (3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_4688 g))

theorem tinyNode107_14_625 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,8)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(2,8)) (t:=(3,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_387 room, tinyNode107_14_388 room, tinyNode107_14_389 room, tinyNode107_14_390 room, True.intro⟩

theorem tinyNode107_14_626 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,9)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,3,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3188 g))

theorem tinyNode107_14_627 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,9)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3182 g))

theorem tinyNode107_14_628 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,9)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3183 g))

theorem tinyNode107_14_629 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,9)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3096 g))

theorem tinyNode107_14_630 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,9)) (tr a (3,3)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3092 g))

theorem tinyNode107_14_631 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,9)) (tr a (3,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(2,9)) (t:=(-3,2))
    (children:=[(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_392 room, (liftBudget (tinyNode107_14_200 room) (by decide)), (liftBudget (tinyNode107_14_201 room) (by decide)), tinyNode107_14_393 room, True.intro⟩

theorem tinyNode107_14_632 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5150 g))

theorem tinyNode107_14_633 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5586 g))

theorem tinyNode107_14_634 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (-2,2)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5585 g))

theorem tinyNode107_14_635 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (-1,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5258 g))

theorem tinyNode107_14_636 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (-1,2)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3350 g))

theorem tinyNode107_14_637 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (-1,2)) (tr a (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=false) (c:=⟨-9,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5216 g))

theorem tinyNode107_14_638 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (-1,2)) (tr a (3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=false) (c:=⟨-7,9,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5257 g))

theorem tinyNode107_14_639 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (0,2)) (tr a (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=false) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5034 g))

theorem tinyNode107_14_640 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (0,2)) (tr a (3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5035 g))

theorem tinyNode107_14_641 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (0,4)) (tr a (1,0)) := by
  apply checkedMove91 (k:=10) (u:=(2,10)) (t:=(3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_406 room, True.intro⟩

theorem tinyNode107_14_642 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (0,4)) (tr a (3,0)) := by
  apply checkedMove91 (k:=10) (u:=(2,10)) (t:=(0,1))
    (children:=[(2,0),(4,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_206 room) (by decide)), tinyNode107_14_402 room, True.intro⟩

theorem tinyNode107_14_643 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (2,2)) (tr a (1,0)) := by
  apply checkedMove91 (k:=10) (u:=(2,10)) (t:=(3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_406 room, True.intro⟩

#print axioms tinyNode107_14_643
end OMA.S_oeis_a225551.SolUpper107
