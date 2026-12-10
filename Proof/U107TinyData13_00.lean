import U91Base
import U92Plan00
import U92Plan03
import U93Rows0500
import U93Rows0600
import U93Rows0700
import U93Rows0800
import U96Foot0601
import U96Foot0700
import U96Foot0701
import U96Foot0802

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_13_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (-2,6)) (tr a (-3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=-1) (m:=false) (c:=⟨-2,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1017 g))

theorem tinyNode107_13_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (-1,6)) (tr a (-3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=-1) (m:=true) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1060 g))

theorem tinyNode107_13_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (0,6)) (tr a (-3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=-1) (m:=true) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_699 g))

theorem tinyNode107_13_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (0,6)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-4,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_698 g))

theorem tinyNode107_13_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (0,6)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-3,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_990 g))

theorem tinyNode107_13_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (0,6)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=-1) (m:=true) (c:=⟨-4,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_698 g))

theorem tinyNode107_13_6 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (0,6)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_699 g))

theorem tinyNode107_13_7 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (1,6)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-5,3,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_679 g))

theorem tinyNode107_13_8 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (1,6)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1060 g))

theorem tinyNode107_13_9 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 5 (tr a (2,6)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-2,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1017 g))

theorem tinyNode107_13_10 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (-2,6)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-6,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1018 g))

theorem tinyNode107_13_11 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (-1,6)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-6,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1061 g))

theorem tinyNode107_13_12 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (-1,6)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-6,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_676 g))

theorem tinyNode107_13_13 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (-1,6)) (tr a (4,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=false) (c:=⟨-6,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1177 g))

theorem tinyNode107_13_14 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (-1,6)) (tr a (4,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-6,4,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1179 g))

theorem tinyNode107_13_15 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (-1,6)) (tr a (4,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-6,3,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1180 g))

theorem tinyNode107_13_16 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (0,6)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(-3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_2 room, tinyNode107_13_3 room, True.intro⟩

theorem tinyNode107_13_17 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (0,6)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-6,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_680 g))

theorem tinyNode107_13_18 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (0,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(-2,1))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_4 room, True.intro⟩

theorem tinyNode107_13_19 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (0,6)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_5 room, tinyNode107_13_6 room, True.intro⟩

theorem tinyNode107_13_20 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (1,5)) (tr a (3,5)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-3,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_1274 g))

theorem tinyNode107_13_21 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (1,5)) (tr a (3,5)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-2,4,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_1273 g))

theorem tinyNode107_13_22 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (1,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(1,6)) (t:=(-2,1))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_7 room, True.intro⟩

theorem tinyNode107_13_23 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (1,6)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-6,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1061 g))

theorem tinyNode107_13_24 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 6 (tr a (2,6)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-6,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_1018 g))

theorem tinyNode107_13_25 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-4,1,5⟩)
      room (by decide) (by decide) (fun _ g => seat92_80 g))

theorem tinyNode107_13_26 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (-2,6)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_13_0 room) (by decide)), tinyNode107_13_10 room, True.intro⟩

theorem tinyNode107_13_27 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (-1,6)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_13_1 room) (by decide)), tinyNode107_13_11 room, True.intro⟩

theorem tinyNode107_13_28 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (-1,6)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,1,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_822 g))

theorem tinyNode107_13_29 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (-1,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-2,1))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_12 room, True.intro⟩

theorem tinyNode107_13_30 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (-1,6)) (tr a (4,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=false) (c:=⟨-5,5,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1178 g))

theorem tinyNode107_13_31 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (-1,6)) (tr a (4,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-6,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1181 g))

theorem tinyNode107_13_32 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (0,6)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-5,3,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_677 g))

theorem tinyNode107_13_33 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (0,6)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-4,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_678 g))

theorem tinyNode107_13_34 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (1,5)) (tr a (3,5)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-4,5,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_1381 g))

theorem tinyNode107_13_35 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (1,5)) (tr a (3,5)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-6,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_1384 g))

theorem tinyNode107_13_36 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (1,5)) (tr a (3,5)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-3,2,5⟩)
      room (by decide) (by decide) (fun _ g => seat92_58 g))

theorem tinyNode107_13_37 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (1,6)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(1,6)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_23 room, (liftBudget (tinyNode107_13_8 room) (by decide)), True.intro⟩

theorem tinyNode107_13_38 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 7 (tr a (2,6)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(2,6)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_24 room, (liftBudget (tinyNode107_13_9 room) (by decide)), True.intro⟩

theorem tinyNode107_13_39 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-2,5)) (tr a (2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=false) (c:=⟨-4,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat92_60 g))

theorem tinyNode107_13_40 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-2,6)) (tr a (1,5)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-6,4,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_1391 g))

theorem tinyNode107_13_41 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-2,6)) (tr a (1,5)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-6,3,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_1392 g))

theorem tinyNode107_13_42 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-2,6)) (tr a (1,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-4,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_278 g))

theorem tinyNode107_13_43 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-1,6)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,6)) (t:=(4,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_13_13 room) (by decide)), tinyNode107_13_30 room, (liftBudget (tinyNode107_13_14 room) (by decide)), (liftBudget (tinyNode107_13_15 room) (by decide)), tinyNode107_13_31 room, True.intro⟩

theorem tinyNode107_13_44 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-1,6)) (tr a (1,5)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-6,1,6⟩)
      room (by decide) (by decide) (fun _ g => seat92_330 g))

theorem tinyNode107_13_45 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-1,6)) (tr a (1,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-4,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat92_331 g))

#print axioms tinyNode107_13_45
end OMA.S_oeis_a225551.SolUpper107
