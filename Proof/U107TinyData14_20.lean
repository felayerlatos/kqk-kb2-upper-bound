import U107TinyData14_07
import U107TinyData14_08
import U107TinyData14_12
import U107TinyData14_13
import U91Base
import U93Rows1201
import U93Rows1202
import U93Rows1203
import U96Foot1200

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_920 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,10)) (tr a (4,3)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5377 g))

theorem tinyNode107_14_921 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,11)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-10,8,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5380 g))

theorem tinyNode107_14_922 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,11)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(1,11)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_618 room, True.intro⟩

theorem tinyNode107_14_923 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,11)) (tr a (2,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(1,11)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_618 room, True.intro⟩

theorem tinyNode107_14_924 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,11)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-10,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5368 g))

theorem tinyNode107_14_925 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,11)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-8,10,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5369 g))

theorem tinyNode107_14_926 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,11)) (tr a (3,2)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(3,2))
    (children:=[(0,0),(0,1),(2,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_334 room) (by decide)), tinyNode107_14_560 room, (liftBudget (tinyNode107_14_335 room) (by decide)), True.intro⟩

theorem tinyNode107_14_927 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,11)) (tr a (3,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(1,11)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_619 room, (liftBudget (tinyNode107_14_384 room) (by decide)), True.intro⟩

theorem tinyNode107_14_928 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,7)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-7,7,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1006 g))

theorem tinyNode107_14_929 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,7)) (tr a (3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-8,4,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1014 g))

theorem tinyNode107_14_930 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,8)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(2,8)) (t:=(3,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_621 room, tinyNode107_14_622 room, tinyNode107_14_623 room, tinyNode107_14_624 room, True.intro⟩

theorem tinyNode107_14_931 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,9)) (tr a (3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6014 g))

theorem tinyNode107_14_932 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,9)) (tr a (3,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6015 g))

theorem tinyNode107_14_933 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,9)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3016 g))

theorem tinyNode107_14_934 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,9)) (tr a (3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3017 g))

theorem tinyNode107_14_935 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,9)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-7,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2995 g))

theorem tinyNode107_14_936 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,9)) (tr a (3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2996 g))

theorem tinyNode107_14_937 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,9)) (tr a (3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-6,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2998 g))

theorem tinyNode107_14_938 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,9)) (tr a (3,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(2,9)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_626 room, tinyNode107_14_627 room, tinyNode107_14_628 room, True.intro⟩

theorem tinyNode107_14_939 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-4,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5433 g))

theorem tinyNode107_14_940 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-11,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5432 g))

theorem tinyNode107_14_941 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-4,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-11,6,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5428 g))

theorem tinyNode107_14_942 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-4,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-10,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5431 g))

theorem tinyNode107_14_943 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-3,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(-2,2))
    (children:=[(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_633 room, True.intro⟩

theorem tinyNode107_14_944 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5589 g))

theorem tinyNode107_14_945 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5511 g))

theorem tinyNode107_14_946 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-3,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5512 g))

theorem tinyNode107_14_947 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-3,3)) (tr a (1,0)) := by
  apply checkedMove91 (k:=11) (u:=(1,9)) (t:=(-3,3))
    (children:=[(0,1),(1,1),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_583 room, tinyNode107_14_584 room, (liftBudget (tinyNode107_14_362 room) (by decide)), tinyNode107_14_586 room, True.intro⟩

theorem tinyNode107_14_948 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-11,6,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5587 g))

theorem tinyNode107_14_949 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5588 g))

theorem tinyNode107_14_950 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-3,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(-3,2))
    (children:=[(-2,0),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_395 room) (by decide)), (liftBudget (tinyNode107_14_396 room) (by decide)), tinyNode107_14_632 room, True.intro⟩

theorem tinyNode107_14_951 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-3,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(-1,2))
    (children:=[(0,0),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_399 room) (by decide)), (liftBudget (tinyNode107_14_400 room) (by decide)), tinyNode107_14_636 room, True.intro⟩

theorem tinyNode107_14_952 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-11,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5154 g))

theorem tinyNode107_14_953 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5147 g))

theorem tinyNode107_14_954 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3359 g))

theorem tinyNode107_14_955 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5085 g))

theorem tinyNode107_14_956 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-1,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5377 g))

theorem tinyNode107_14_957 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-1,3)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5078 g))

theorem tinyNode107_14_958 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-1,3)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5079 g))

theorem tinyNode107_14_959 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-1,3)) (tr a (3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=false) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5375 g))

theorem tinyNode107_14_960 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-1,3)) (tr a (3,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5376 g))

theorem tinyNode107_14_961 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(-1,2))
    (children:=[(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_635 room, True.intro⟩

theorem tinyNode107_14_962 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (-1,6)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(-1,2))
    (children:=[(0,0),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_399 room) (by decide)), (liftBudget (tinyNode107_14_400 room) (by decide)), tinyNode107_14_636 room, True.intro⟩

theorem tinyNode107_14_963 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (0,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5119 g))

theorem tinyNode107_14_964 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (0,3)) (tr a (3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5114 g))

theorem tinyNode107_14_965 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (0,3)) (tr a (3,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5115 g))

#print axioms tinyNode107_14_965
end OMA.S_oeis_a225551.SolUpper107
