import U107TinyData14_03
import U107TinyData14_04
import U107TinyData14_07
import U107TinyData14_08
import U107TinyData14_11
import U107TinyData14_12
import U107TinyData14_13
import U91Base
import U93Rows1201
import U93Rows1202
import U93Rows1203

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_874 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3065 g))

theorem tinyNode107_14_875 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3075 g))

theorem tinyNode107_14_876 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (0,4)) (tr a (3,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=false) (c:=⟨-7,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2995 g))

theorem tinyNode107_14_877 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (0,4)) (tr a (3,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2996 g))

theorem tinyNode107_14_878 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (2,4)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=true) (c:=⟨-9,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6005 g))

theorem tinyNode107_14_879 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (2,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6014 g))

theorem tinyNode107_14_880 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (2,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3016 g))

theorem tinyNode107_14_881 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2995 g))

theorem tinyNode107_14_882 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (2,4)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5054 g))

theorem tinyNode107_14_883 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (2,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4682 g))

theorem tinyNode107_14_884 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(1,9)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_364 room) (by decide)), tinyNode107_14_592 room, (liftBudget (tinyNode107_14_186 room) (by decide)), True.intro⟩

theorem tinyNode107_14_885 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (2,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(1,9)) (t:=(-3,3))
    (children:=[(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_582 room, tinyNode107_14_583 room, tinyNode107_14_584 room, tinyNode107_14_585 room, True.intro⟩

theorem tinyNode107_14_886 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5093 g))

theorem tinyNode107_14_887 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-8,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5094 g))

theorem tinyNode107_14_888 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3098 g))

theorem tinyNode107_14_889 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5088 g))

theorem tinyNode107_14_890 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,9)) (tr a (3,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(1,9)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_587 room, tinyNode107_14_588 room, tinyNode107_14_589 room, True.intro⟩

theorem tinyNode107_14_891 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-10,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5287 g))

theorem tinyNode107_14_892 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5147 g))

theorem tinyNode107_14_893 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-10,8,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5259 g))

theorem tinyNode107_14_894 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5286 g))

theorem tinyNode107_14_895 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (-1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5119 g))

theorem tinyNode107_14_896 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (-1,3)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5114 g))

theorem tinyNode107_14_897 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (-1,3)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5115 g))

theorem tinyNode107_14_898 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (-1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(1,10)) (t:=(-3,2))
    (children:=[(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_599 room, (liftBudget (tinyNode107_14_371 room) (by decide)), (liftBudget (tinyNode107_14_372 room) (by decide)), tinyNode107_14_601 room, True.intro⟩

theorem tinyNode107_14_899 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (-1,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(1,10)) (t:=(-1,2))
    (children:=[(0,0),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_374 room) (by decide)), tinyNode107_14_603 room, tinyNode107_14_604 room, True.intro⟩

theorem tinyNode107_14_900 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5048 g))

theorem tinyNode107_14_901 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5049 g))

theorem tinyNode107_14_902 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(1,9)) (t:=(2,3))
    (children:=[(-1,1),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_593 room, (liftBudget (tinyNode107_14_187 room) (by decide)), tinyNode107_14_594 room, True.intro⟩

theorem tinyNode107_14_903 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_539 room, tinyNode107_14_540 room, tinyNode107_14_542 room, True.intro⟩

theorem tinyNode107_14_904 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (2,3)) (tr a (1,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(2,3))
    (children:=[(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_161 room) (by decide)), tinyNode107_14_542 room, True.intro⟩

theorem tinyNode107_14_905 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5038 g))

theorem tinyNode107_14_906 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,2)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=11) (u:=(1,10)) (t:=(-3,2))
    (children:=[(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_599 room, True.intro⟩

theorem tinyNode107_14_907 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,2)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=11) (u:=(1,10)) (t:=(-4,2))
    (children:=[(-3,0),(-1,0),(-1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_368 room) (by decide)), (liftBudget (tinyNode107_14_369 room) (by decide)), tinyNode107_14_598 room, True.intro⟩

theorem tinyNode107_14_908 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,2)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=11) (u:=(1,10)) (t:=(-2,2))
    (children:=[(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_602 room, True.intro⟩

theorem tinyNode107_14_909 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,2)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(1,10)) (t:=(-3,2))
    (children:=[(-2,0),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_370 room) (by decide)), (liftBudget (tinyNode107_14_371 room) (by decide)), tinyNode107_14_600 room, True.intro⟩

theorem tinyNode107_14_910 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(3,3))
    (children:=[(-2,0),(-2,1),(-1,1),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_323 room) (by decide)), tinyNode107_14_544 room, tinyNode107_14_545 room, tinyNode107_14_546 room, True.intro⟩

theorem tinyNode107_14_911 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5391 g))

theorem tinyNode107_14_912 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5392 g))

theorem tinyNode107_14_913 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5115 g))

theorem tinyNode107_14_914 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,3)) (tr a (1,0)) := by
  apply checkedMove91 (k:=11) (u:=(2,9)) (t:=(3,3))
    (children:=[(0,1),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_629 room, (liftBudget (tinyNode107_14_203 room) (by decide)), tinyNode107_14_630 room, True.intro⟩

theorem tinyNode107_14_915 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5387 g))

theorem tinyNode107_14_916 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (3,4)) (tr a (2,1)) := by
  apply checkedMove91 (k:=11) (u:=(1,10)) (t:=(5,2))
    (children:=[(1,0),(1,1),(2,0),(3,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_381 room) (by decide)), tinyNode107_14_614 room, (liftBudget (tinyNode107_14_382 room) (by decide)), tinyNode107_14_615 room, True.intro⟩

theorem tinyNode107_14_917 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (4,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5375 g))

theorem tinyNode107_14_918 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (4,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5376 g))

theorem tinyNode107_14_919 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (4,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5078 g))

#print axioms tinyNode107_14_919
end OMA.S_oeis_a225551.SolUpper107
