import U91Base
import U91HighGraph13
import U91HighGraph22
import U92Plan02
import U93Rows0400
import U93Rows0500
import U93Rows0600
import U93Rows0700
import U93Rows0702
import U96Foot0500
import U96Foot0600
import U96Foot0700
import U96Foot0801
import U96Foot0802

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_12_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 4 (tr a (0,5)) (tr a (2,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=-1) (m:=true) (c:=⟨-3,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_100 g))

theorem tinyNode107_12_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 4 (tr a (1,5)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-4,2,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_315 g))

theorem tinyNode107_12_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 4 (tr a (2,5)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=1) (m:=true) (c:=⟨-2,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_1374 g))

theorem tinyNode107_12_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 5 (tr a (-1,5)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-3,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_135 g))

theorem tinyNode107_12_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 5 (tr a (0,5)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_12_0 room, True.intro⟩

theorem tinyNode107_12_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 5 (tr a (0,5)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-5,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_101 g))

theorem tinyNode107_12_6 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 5 (tr a (1,5)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=-1) (m:=true) (c:=⟨-5,2,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_316 g))

theorem tinyNode107_12_7 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 5 (tr a (2,5)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=-1) (m:=true) (c:=⟨-5,2,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_1375 g))

theorem tinyNode107_12_8 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (-2,5)) (tr a (1,4)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-2,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_335 g))

theorem tinyNode107_12_9 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (-2,5)) (tr a (1,4)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-5,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_336 g))

theorem tinyNode107_12_10 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (-2,5)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,1,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_691 g))

theorem tinyNode107_12_11 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (-1,5)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,5)) (t:=(-2,1))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_12_3 room, True.intro⟩

theorem tinyNode107_12_12 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (-1,5)) (tr a (1,4)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,1,5⟩)
      room (by decide) (by decide) (fun _ g => seat92_240 g))

theorem tinyNode107_12_13 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (-1,5)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,1,5⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_2209 g))

theorem tinyNode107_12_14 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (-1,5)) (tr a (2,4)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-5,2,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_334 g))

theorem tinyNode107_12_15 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (0,5)) (tr a (1,4)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-2,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_347 g))

theorem tinyNode107_12_16 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (0,5)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-3,1,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_348 g))

theorem tinyNode107_12_17 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (0,5)) (tr a (3,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-4,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_317 g))

theorem tinyNode107_12_18 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (0,5)) (tr a (3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-4,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_334 g))

theorem tinyNode107_12_19 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (0,5)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-4,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_339 g))

theorem tinyNode107_12_20 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (0,5)) (tr a (3,4)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_331 g))

theorem tinyNode107_12_21 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (1,5)) (tr a (2,4)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-2,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_338 g))

theorem tinyNode107_12_22 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (1,5)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(1,5)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_12_6 room, (liftBudget (tinyNode107_12_1 room) (by decide)), True.intro⟩

theorem tinyNode107_12_23 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 6 (tr a (2,5)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(2,5)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_12_7 room, (liftBudget (tinyNode107_12_2 room) (by decide)), True.intro⟩

theorem tinyNode107_12_24 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,4)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-6,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_119 g))

theorem tinyNode107_12_25 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-6,2,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_120 g))

theorem tinyNode107_12_26 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 7 (tr a (0,5)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_12_17 room, tinyNode107_12_18 room, (liftBudget (tinyNode107_12_5 room) (by decide)), tinyNode107_12_19 room, True.intro⟩

theorem tinyNode107_12_27 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-6,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_1429 g))

theorem tinyNode107_12_28 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_2753 g))

theorem tinyNode107_12_29 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 7 (tr a (0,5)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_689 g))

theorem tinyNode107_12_30 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 7 (tr a (0,5)) (tr a (3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat93_690 g))

theorem tinyNode107_12_31 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 7 (tr a (1,5)) (tr a (2,4)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-6,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_339 g))

theorem tinyNode107_12_32 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 8 (tr a (1,5)) (tr a (2,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-4,2,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_1943 g))

theorem tinyNode107_12_33 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 8 (tr a (1,5)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-5,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_835 g))

theorem tinyNode107_12_34 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 8 (tr a (1,5)) (tr a (3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-6,4,5⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_1372 g))

theorem tinyNode107_12_35 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 8 (tr a (2,5)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-5,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_1470 g))

theorem tinyNode107_12_36 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-12,12,20⟩) :
    Win n 8 (tr a (2,5)) (tr a (3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-5,2,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_1471 g))

#print axioms tinyNode107_12_36
end OMA.S_oeis_a225551.SolUpper107
