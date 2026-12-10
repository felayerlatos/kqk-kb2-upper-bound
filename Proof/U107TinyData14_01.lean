import U107TinyData14_00
import U91Base
import U93Rows0701
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U93Rows0803

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_46 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (2,8)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-7,4,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1985 g))

theorem tinyNode107_14_47 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-2,7)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(-4,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_0 room) (by decide)), tinyNode107_14_14 room, True.intro⟩

theorem tinyNode107_14_48 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,6)) (tr a (1,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-5,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1550 g))

theorem tinyNode107_14_49 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-6,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_3004 g))

theorem tinyNode107_14_50 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1355 g))

theorem tinyNode107_14_51 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,7)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-4,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1 room) (by decide)), tinyNode107_14_15 room, True.intro⟩

theorem tinyNode107_14_52 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,7)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2 room) (by decide)), tinyNode107_14_16 room, True.intro⟩

theorem tinyNode107_14_53 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,7)) (tr a (5,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=false) (c:=⟨-6,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3454 g))

theorem tinyNode107_14_54 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,7)) (tr a (5,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-7,5,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1182 g))

theorem tinyNode107_14_55 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,8)) (tr a (-5,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-8,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_5220 g))

theorem tinyNode107_14_56 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,8)) (tr a (-4,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-8,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_3269 g))

theorem tinyNode107_14_57 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,8)) (tr a (-3,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-8,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_3093 g))

theorem tinyNode107_14_58 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,8)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=false) (c:=⟨-8,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1681 g))

theorem tinyNode107_14_59 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,8)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-8,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1683 g))

theorem tinyNode107_14_60 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,9)) (tr a (0,1)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-2) (m:=true) (c:=⟨-2,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5388 g))

theorem tinyNode107_14_61 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,9)) (tr a (2,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=false) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_1836 g))

theorem tinyNode107_14_62 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,9)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=false) (c:=⟨-8,4,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5082 g))

theorem tinyNode107_14_63 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (-1,9)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-8,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3472 g))

theorem tinyNode107_14_64 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-6,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1219 g))

theorem tinyNode107_14_65 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (-3,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-6,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1217 g))

theorem tinyNode107_14_66 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (-3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1218 g))

theorem tinyNode107_14_67 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-6,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1080 g))

theorem tinyNode107_14_68 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-4,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1081 g))

theorem tinyNode107_14_69 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1056 g))

theorem tinyNode107_14_70 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1056 g))

theorem tinyNode107_14_71 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (3,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-6,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1217 g))

theorem tinyNode107_14_72 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-5,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1218 g))

theorem tinyNode107_14_73 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,7)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-6,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1219 g))

theorem tinyNode107_14_74 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,8)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-8,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1594 g))

theorem tinyNode107_14_75 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,8)) (tr a (-4,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-8,4,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2983 g))

theorem tinyNode107_14_76 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,8)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-8,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1681 g))

theorem tinyNode107_14_77 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,8)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-8,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1571 g))

theorem tinyNode107_14_78 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,8)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(-5,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_29 room, tinyNode107_14_30 room, True.intro⟩

theorem tinyNode107_14_79 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,8)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(-4,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_31 room, tinyNode107_14_32 room, True.intro⟩

theorem tinyNode107_14_80 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,8)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(-3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_33 room, tinyNode107_14_34 room, True.intro⟩

theorem tinyNode107_14_81 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,9)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3062 g))

theorem tinyNode107_14_82 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,9)) (tr a (-4,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5363 g))

theorem tinyNode107_14_83 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (0,9)) (tr a (2,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-3,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3059 g))

theorem tinyNode107_14_84 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,7)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-6,4,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1070 g))

theorem tinyNode107_14_85 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,7)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1355 g))

theorem tinyNode107_14_86 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,8)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-8,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1594 g))

theorem tinyNode107_14_87 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,8)) (tr a (-3,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-8,4,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2983 g))

theorem tinyNode107_14_88 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,8)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-8,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1683 g))

theorem tinyNode107_14_89 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,8)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-8,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1681 g))

theorem tinyNode107_14_90 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,8)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(1,8)) (t:=(-4,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_39 room, tinyNode107_14_40 room, True.intro⟩

theorem tinyNode107_14_91 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,8)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(1,8)) (t:=(-3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_41 room, tinyNode107_14_42 room, True.intro⟩

#print axioms tinyNode107_14_91
end OMA.S_oeis_a225551.SolUpper107
