import U107TinyData14_00
import U107TinyData14_01
import U91Base
import U92Plan02
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U93Rows0803
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows0903

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_92 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,9)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_1844 g))

theorem tinyNode107_14_93 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,9)) (tr a (-4,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-8,5,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5404 g))

theorem tinyNode107_14_94 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,9)) (tr a (-1,1)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-3,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3059 g))

theorem tinyNode107_14_95 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,9)) (tr a (2,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-2,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5388 g))

theorem tinyNode107_14_96 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (1,9)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-3,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3059 g))

theorem tinyNode107_14_97 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (2,7)) (tr a (0,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-6,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_3208 g))

theorem tinyNode107_14_98 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (2,7)) (tr a (0,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1056 g))

theorem tinyNode107_14_99 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (2,8)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=-1) (m:=true) (c:=⟨-8,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1597 g))

theorem tinyNode107_14_100 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (2,8)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-8,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1594 g))

theorem tinyNode107_14_101 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (2,8)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(2,8)) (t:=(-3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_45 room, tinyNode107_14_46 room, True.intro⟩

theorem tinyNode107_14_102 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 8 (tr a (2,9)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-2,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5388 g))

theorem tinyNode107_14_103 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-2,8)) (tr a (-3,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=false) (c:=⟨-7,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2989 g))

theorem tinyNode107_14_104 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-2,8)) (tr a (-3,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-7,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2992 g))

theorem tinyNode107_14_105 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-2,9)) (tr a (1,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-2) (m:=false) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3060 g))

theorem tinyNode107_14_106 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-2,9)) (tr a (1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3063 g))

theorem tinyNode107_14_107 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-2,9)) (tr a (1,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=false) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5112 g))

theorem tinyNode107_14_108 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-2,10)) (tr a (1,1)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-2) (m:=false) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5036 g))

theorem tinyNode107_14_109 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,6)) (tr a (1,6)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=false) (c:=⟨-5,4,6⟩)
      room (by decide) (by decide) (fun _ g => seat92_208 g))

theorem tinyNode107_14_110 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-8,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3005 g))

theorem tinyNode107_14_111 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-6,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1362 g))

theorem tinyNode107_14_112 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-7,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1363 g))

theorem tinyNode107_14_113 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,7)) (tr a (1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,7)) (t:=(5,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_18 room) (by decide)), tinyNode107_14_53 room, (liftBudget (tinyNode107_14_19 room) (by decide)), (liftBudget (tinyNode107_14_20 room) (by decide)), tinyNode107_14_54 room, True.intro⟩

theorem tinyNode107_14_114 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-4,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-7,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_3052 g))

theorem tinyNode107_14_115 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-4,3)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-9,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_5414 g))

theorem tinyNode107_14_116 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-3,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-7,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_3095 g))

theorem tinyNode107_14_117 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,8)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-5,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_21 room) (by decide)), tinyNode107_14_55 room, True.intro⟩

theorem tinyNode107_14_118 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,8)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=false) (c:=⟨-7,5,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1682 g))

theorem tinyNode107_14_119 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,8)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-4,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_22 room) (by decide)), tinyNode107_14_56 room, True.intro⟩

theorem tinyNode107_14_120 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,9)) (tr a (0,1)) (tr a (-4,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-4) (m:=true) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5389 g))

theorem tinyNode107_14_121 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,9)) (tr a (0,1)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-3) (m:=true) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3088 g))

theorem tinyNode107_14_122 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,9)) (tr a (1,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=false) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5039 g))

theorem tinyNode107_14_123 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,9)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=false) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3060 g))

theorem tinyNode107_14_124 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,9)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3063 g))

theorem tinyNode107_14_125 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,9)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_61 room, True.intro⟩

theorem tinyNode107_14_126 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,9)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_62 room, tinyNode107_14_63 room, True.intro⟩

theorem tinyNode107_14_127 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,10)) (tr a (1,1)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-2) (m:=true) (c:=⟨-3,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5116 g))

theorem tinyNode107_14_128 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,10)) (tr a (1,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=false) (c:=⟨-9,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5214 g))

theorem tinyNode107_14_129 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,10)) (tr a (2,1)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-2) (m:=true) (c:=⟨-4,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5364 g))

theorem tinyNode107_14_130 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,10)) (tr a (2,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=false) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5036 g))

theorem tinyNode107_14_131 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,10)) (tr a (2,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-9,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5365 g))

theorem tinyNode107_14_132 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,10)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=false) (c:=⟨-9,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5381 g))

theorem tinyNode107_14_133 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,10)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5032 g))

theorem tinyNode107_14_134 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (-1,10)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-9,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5382 g))

theorem tinyNode107_14_135 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-6,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1015 g))

theorem tinyNode107_14_136 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-6,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1055 g))

theorem tinyNode107_14_137 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(-3,2))
    (children:=[(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_64 room, (liftBudget (tinyNode107_14_23 room) (by decide)), tinyNode107_14_65 room, tinyNode107_14_66 room, True.intro⟩

#print axioms tinyNode107_14_137
end OMA.S_oeis_a225551.SolUpper107
