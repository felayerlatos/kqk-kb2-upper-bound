import U107TinyData13_00
import U91Base
import U93Rows0900
import U93Rows0903
import U94Feet0800
import U94Feet1000
import U96Foot0800
import U96Foot0801
import U96Foot0802
import U96Foot0900
import U96Foot0901
import U96Foot0902
import U96Foot1000

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_13_46 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-1,6)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=false) (c:=⟨-5,4,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_816 g))

theorem tinyNode107_13_47 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-1,6)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=false) (c:=⟨-5,4,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_821 g))

theorem tinyNode107_13_48 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (-1,6)) (tr a (2,5)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-5,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_1385 g))

theorem tinyNode107_13_49 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (0,6)) (tr a (0,4)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-5,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_907 g))

theorem tinyNode107_13_50 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (0,6)) (tr a (0,4)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_907 g))

theorem tinyNode107_13_51 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (0,6)) (tr a (1,5)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-5,4,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_1282 g))

theorem tinyNode107_13_52 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (0,6)) (tr a (1,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-4,2,6⟩)
      room (by decide) (by decide) (fun _ g => seat94_19 g))

theorem tinyNode107_13_53 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (0,6)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_32 room, tinyNode107_13_33 room, (liftBudget (tinyNode107_13_17 room) (by decide)), True.intro⟩

theorem tinyNode107_13_54 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (1,5)) (tr a (3,5)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-5,3,5⟩)
      room (by decide) (by decide) (fun _ g => seat96_1383 g))

theorem tinyNode107_13_55 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 8 (tr a (1,6)) (tr a (2,5)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-5,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_1270 g))

theorem tinyNode107_13_56 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_46 room, tinyNode107_13_47 room, (liftBudget (tinyNode107_13_28 room) (by decide)), True.intro⟩

theorem tinyNode107_13_57 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,5))
    (children:=[(-1,3),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_39 room, (liftBudget (tinyNode107_13_25 room) (by decide)), True.intro⟩

theorem tinyNode107_13_58 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (0,6)) (tr a (0,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-4,6,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_756 g))

theorem tinyNode107_13_59 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (0,6)) (tr a (0,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-4,6,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_756 g))

theorem tinyNode107_13_60 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (0,6)) (tr a (2,5)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-6,3,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_1644 g))

theorem tinyNode107_13_61 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (0,6)) (tr a (2,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-5,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_4731 g))

theorem tinyNode107_13_62 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (0,6)) (tr a (3,5)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-6,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_1380 g))

theorem tinyNode107_13_63 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (0,6)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-5,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_276 g))

theorem tinyNode107_13_64 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (0,6)) (tr a (3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-5,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat93_277 g))

theorem tinyNode107_13_65 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (1,6)) (tr a (-1,2)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-6,4,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_470 g))

theorem tinyNode107_13_66 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (1,6)) (tr a (2,5)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-4,6,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_1281 g))

theorem tinyNode107_13_67 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (1,6)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(1,5)) (t:=(3,5))
    (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_13_34 room) (by decide)), tinyNode107_13_54 room, (liftBudget (tinyNode107_13_20 room) (by decide)), (liftBudget (tinyNode107_13_21 room) (by decide)), (liftBudget (tinyNode107_13_35 room) (by decide)), (liftBudget (tinyNode107_13_36 room) (by decide)), True.intro⟩

theorem tinyNode107_13_68 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 9 (tr a (2,6)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(1,5)) (t:=(3,5))
    (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_13_34 room) (by decide)), tinyNode107_13_54 room, (liftBudget (tinyNode107_13_20 room) (by decide)), (liftBudget (tinyNode107_13_21 room) (by decide)), (liftBudget (tinyNode107_13_35 room) (by decide)), (liftBudget (tinyNode107_13_36 room) (by decide)), True.intro⟩

theorem tinyNode107_13_69 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 10 (tr a (0,6)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(0,4))
    (children:=[(-1,1),(-1,2),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_13_49 room) (by decide)), tinyNode107_13_58 room, (liftBudget (tinyNode107_13_50 room) (by decide)), tinyNode107_13_59 room, True.intro⟩

theorem tinyNode107_13_70 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 10 (tr a (1,6)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(1,6)) (t:=(-1,2))
    (children:=[(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_13_65 room, True.intro⟩

theorem tinyNode107_13_71 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 10 (tr a (1,6)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-4,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat94_34 g))

theorem tinyNode107_13_72 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 10 (tr a (1,6)) (tr a (3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-6,4,6⟩)
      room (by decide) (by decide) (fun _ g => seat94_35 g))

theorem tinyNode107_13_73 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 10 (tr a (2,6)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-5,5,6⟩)
      room (by decide) (by decide) (fun _ g => seat96_842 g))

theorem tinyNode107_13_74 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-13,13,20⟩) :
    Win n 10 (tr a (2,6)) (tr a (3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-7,3,6⟩)
      room (by decide) (by decide) (fun _ g => seat94_21 g))

#print axioms tinyNode107_13_74
end OMA.S_oeis_a225551.SolUpper107
